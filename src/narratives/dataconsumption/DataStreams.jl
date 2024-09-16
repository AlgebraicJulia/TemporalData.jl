using ACSets, ACSets.ADTs
using ACSets.ADTs: AbstractACSetSpec
using Catlab
using MLStyle
using MLStyle.Modules.Cond
# using TemporalData
# TODO time is not always integer
const Time = Union{Int, Vector{Int}}

""" Arrow type"""
struct Arrow{T}
    src::T
    tgt::T
end

""" This is a convenience method to quickly specify morphisms """
→(src::Time, tgt::Time) = Arrow{Time}(src, tgt)

@data UpdateStatement <: AbstractACSetSpec begin
    Add(s::Statement)
    Remove(s::Statement, cascading::Bool)
    Merge(table::Symbol, part1::Int, part2::Int)
end

# TODO
Base.show(io::IO, us::UpdateStatement) = @match us begin
    ::Add => print(io, "$(us.s)")
    ::Remove => print(io, "$(us.s)")
    ::Merge => print(io, "$(us.table)")
end

values(t::UpdateStatement) = @match t begin
    Add(s::Statement) || Remove(s::Statement, _) => getfield.(s.element, :_1)
    _ => nothing
end

@as_record struct TimedStatement{Time} <: AbstractACSetSpec
    s::UpdateStatement
    t::Time
end

function Base.show(io::IO, ts::TimedStatement{Time}) where Time
    print(io, "$(ts.s)")
end

values(ts::TimedStatement{T}) where T = values(ts.s)

TimedStatement(Add(Statement(:V, [])), 1)

""" adding data """
function add_data!(X::Sheaf, ts::TimedStatement{Time}) where Time
    @match ts begin
        TimedStatement(s::Add, t) => add_data!(X, t, s)
        _ => 0
    end
end

""" removing data """
function remove_data!(X::Sheaf, ts::TimedStatement{Time}) where Time
    @match ts begin
        TimedStatement(s::Remove, t) => remove_data!(X, t, s)
        _ => 0
    end
end

""" merging data """
function merge_data!(X::Sheaf, ts::TimedStatement{Time}) where Time
    @match ts begin
        TimedStatement(s::Merge, t) => t
        _ => 0
    end
end

@as_record struct ACSetSpecStream <: AbstractACSetSpec
    acstype::Union{Symbol,Expr}
    body::Vector{TimedStatement}
end

#####################################

@data TimedStatement <: AbstractACSetSpec begin
    Add(s::Statement, t::Union{Time, Arrow{Time}})
    Delete(s::Statement, t::Union{Time, Arrow{Time}})
    Merge(table::Symbol, part1::Int, part2::Int, t::Time)
end

values(t::TimedStatement) = @match t begin
    Add(s::Statement, _) || Delete(s::Statement, _) => getfield.(s.element, :_1)
    _ => nothing
end

function TemporalData.add_data!(X::Sheaf, ts::Add)
    @match ts.s.table begin
        :V => add_data!(X, Interval(ts.t...), ts.s.element[1]._1)
        :E => add_data!(X, hom(X)(Interval(ts.t.src...), Interval(ts.t.tgt...)), ts.s.element[1]._1)
        _ => error("not implemented!")
    end
end

@as_record struct ACSetSpecStream <: AbstractACSetSpec
    acstype::Union{Symbol,Expr}
    body::Vector{TimedStatement}
end

Base.show(io::IO, s::ACSetSpecStream) = print(io, "$(s.body)")

Base.show(io::IO, ts::TimedStatement) = @match ts begin
    Add(s, t) => print(io, s)
    Delete(s, t) => print(io, s)
    Merge(table, p1, p2, t) => print(io, table)
end

# SORTING

Base.isless(x::Time, y::Time) = max(x...) < max(y...) 

Base.isless(x::TimedStatement, y::TimedStatement) = @match (x,y) begin
    (Add(Statement(:V, _), tx), Add(Statement(:V, _), ty)) => tx < ty
    (Add(Statement(:V, _),  _), Add(Statement(:E, _),  _)) => true
    (Add(Statement(:E, _), tx), Add(Statement(:E, _), ty)) => tx < ty
    _ => error("Unimplemented isless method for $x and $y")
end

function Base.sort(stream::ACSetSpecStream)
    ACSetSpecStream(stream.acstype, Base.sort(data::Vector{TimedStatements}))
end

function ingest!(X::Sheaf, stream::ACSetSpecStream)
    foreach(stream.body) do ts
        @cond begin
            ts isa Add => add_data!(X, ts)
            _ => nothing
        end
    end
end

# TODO only works for Add!
# foreach(stream.body) do ts
#     @cond begin
#         # TODO I'm indexing the Value here. Do we want to support the ADT?
#         ts.s.table == :V => add_data!(X, Interval(ts.t...), ts.s.element[1]._1)
#         ts.s.table == :E => add_data!(X, SIE(Interval(ts.t.src...), Interval(ts.t.tgt...))
#                                       , ts.s.element[1]._1)
#         _ => nothing
#     end
# end
