module DataStreams

using ACSets, ACSets.ADTs
using ACSets.ADTs: AbstractACSetSpec
using Catlab
import Catlab.Theories: ob, hom
using MLStyle
using MLStyle.Modules.Cond

using ...Sheaves

struct Time{T}
    val::T
end

""" Arrow type"""
struct Arrow{T}
    src::T
    tgt::T
end

""" This is a convenience method to quickly specify morphisms """
→(src::Time, tgt::Time) = Arrow{Time}(src, tgt)

# These define what operations can be applied to an ACSet
@data UpdateStatement <: AbstractACSetSpec begin
    Add(s::Statement)
    Remove(s::Statement, cascading::Bool)
    Merge(table::Symbol, part1::Int, part2::Int)
end
export Add, Remove, Merge
# TODO make Statements callable

# TODO
Base.show(io::IO, us::UpdateStatement) = @match us begin
    ::Add || ::Remove => print(io, "$(us.s)")
    ::Merge => print(io, "$(us.table)")
end

values(t::UpdateStatement) = @match t begin
    Add(s::Statement) || Remove(s::Statement, _) => getfield.(s.element, :_1)
    _ => nothing
end
export values

@as_record struct TimedStatement{Time} <: AbstractACSetSpec
    s::UpdateStatement
    t::Time
end
export TimedStatement

function Base.show(io::IO, ts::TimedStatement{Time}) where Time
    print(io, "$(ts.s) @ time $(ts.t)")
end

values(ts::TimedStatement{T}) where T = values(ts.s)

@as_record struct ACSetSpecStream <: AbstractACSetSpec
    acstype::Union{Symbol,Expr}
    body::Vector{TimedStatement}
end
export ACSetSpecStream

Base.show(io::IO, s::ACSetSpecStream) = print(io, "$(s.body)")

# TODO
Base.show(io::IO, ts::TimedStatement) = @match ts begin
    TimedStatement(Add(s), t) => print(io, s)
    TimedStatement(Remove(s, t), t) => print(io, s)
    TimedStatement(Merge(s, p1, p2), t) => error("not implemeneted")
    _ => nothing
end

function ingest!(X::Sheaf, stream::ACSetSpecStream)
    sort!(stream)
    foreach(stream.body) do timed_stmt
        execute!(X, timed_stmt.s, timed_stmt.t)
    end
end
export ingest!

function execute! end
export execute!

# TODO V and E will vary. We need 
function execute!(X::Sheaf{S,Vi,Ei,Vx,Ex}, 
        stmt::Add, time::Union{Vi,Ei}) where {S,Vi,Ei,Vx,Ex}
    @match stmt.s.table begin
        :V => add!(X, time, stmt.s.element[1]._1)
        :E => add!(X, time, stmt.s.element[1]._1)
        _ => error("not implemented!")
    end
end

function execute!(X::Sheaf{S,Vi,Ei,Vx,Ex}, stmt::Remove, time::Union{Vi,Ei}) where {S,Vi,Ei,Vx,Ex}
    @match stmt.s.table begin
        :V => remove!(X, time, stmt.cascading)
        :E => remove!(X, time, stmt.cascading)
        _ => error("not implemented")
    end
end

# TODO
function execute!(X::Sheaf{S,Vi,Ei,Vx,Ex}, stmt::Merge, time::Union{Vi,Ei}) where {S,Vi,Ei,Vx,Ex} 
    @match stmt.s.table begin
        _ => error("not implemented")
    end
end

function merge_data!(table::Symbol, part1::Int, part2::Int)
    @match table begin
        _ => nothing
    end
end

# ob(X, x) = ob(X)(x)
# hom(X, e) = hom(X)(Interval(e.src), Interval(e.tgt))

## SORTING

# biases the top element of a time
Base.isless(x::Time, y::Time) = max(x.val...) < max(y.val...) 

Base.isless(x::TimedStatement, y::TimedStatement) = @match (x,y) begin
    (TimedStatement(Add(Statement(:V, _)),  _), TimedStatement(Add(Statement(:E, _)),  _)) => true
    (TimedStatement(Add(Statement(:E, _)),  _), TimedStatement(Add(Statement(:V, _)),  _)) => false
    (TimedStatement(Add(Statement(:V, _)), tx), TimedStatement(Add(Statement(:V, _)), ty)) => tx < ty
    (TimedStatement(Add(Statement(:E, _)), tx), TimedStatement(Add(Statement(:E, _)), ty)) => tx < ty
    _ => error("Unimplemented isless method for $x and $y")
end

Base.sort(stream::ACSetSpecStream) = ACSetSpecStream(stream.acstype, Base.sort(stream.body))
Base.sort!(stream::ACSetSpecStream) = ACSetSpecStream(stream.acstype, Base.sort!(stream.body))

end

