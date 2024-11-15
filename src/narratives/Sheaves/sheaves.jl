using Catlab
import Catlab: functor, src, tgt, Span, Cospan
import Catlab.CategoricalAlgebra.Categories: CatSize
import Catlab.Theories: dom, codom, id, ob, hom
import Catlab.CategoricalAlgebra: legs, apex, feet, colimit, limit
using Catlab.Graphs.BasicGraphs: Graph

using ACSets, ACSets.ADTs
import ACSets: add_part!

# other dependencies
using MLStyle, MLStyle.Modules.AST, MLStyle.Modules.Cond
using DataStructures
using ComponentArrays

using ...IntervalSite
using ...IntervalSite: top, bot, Interval, SIE, DiscreteTime
import ...IntervalSite: site

import Base: ∈, *, get, getindex

leftleg(x::Union{Multispan{Ob,Hom,K}, Multicospan{Ob,Hom,K}}) where {Ob,Hom,K} = legs(x)[1]
rightleg(x::Union{Multispan{Ob,Hom,K}, Multicospan{Ob,Hom,K}}) where {Ob,Hom,K} = legs(x)[2]
leftfoot(x::Union{Multispan{Ob,Hom,K}, Multicospan{Ob,Hom,K}}) where {Ob,Hom,K} = feet(x)[1]
rightfoot(x::Union{Multispan{Ob,Hom,K}, Multicospan{Ob,Hom,K}}) where {Ob,Hom,K} = feet(x)[2]

export leftleg, rightleg, leftfoot, rightfoot

struct SmallCatSize <: CatSize end

# schema for presheaf
SchPresheaf = BasicSchema([:V, :E], [(:src,:E,:V),(:tgt,:E,:V)],
    [:VIdx, :EIdx, :VLabel, :ELabel],
    [(:vlabel, :V, :VLabel), (:vidx, :V, :VIdx)
     ,(:elabel, :E, :ELabel), (:eidx, :E, :EIdx)]);
export SchPresheaf

@acset_type PresheafACSet(SchPresheaf, index=[:src, :tgt])

abstract type AbstractSheaf end
export AbstractSheaf

mutable struct Sheaf{T,VIdx,EIdx,VLabel,ELabel} <: AbstractSheaf
    site::T
    data::PresheafACSet{VIdx,EIdx,Union{VLabel,Missing},Union{ELabel,Missing}}
    #
    function Sheaf(site::T, ::Type{A}) where {T,A<:ACSet}
        data = PresheafACSet{ob(site), hom(site), Union{A, Missing}, Union{ACSetTransformation, Missing}}()
        new{T, ob(site), hom(site), A, ACSetTransformation}(site, data)
    end
end
export Sheaf

# accessors
site(X::Sheaf) = X.site
data(X::Sheaf) = X.data
export site, data

# returns vec map
vlabel(X::Sheaf) = data(X).subparts.vlabel.m
elabel(X::Sheaf) = data(X).subparts.elabel.m
vidx(X::Sheaf) = data(X).subparts.vidx.m
eidx(X::Sheaf) = data(X).subparts.eidx.m
src(X::Sheaf) = data(X).subparts.src.m
tgt(X::Sheaf) = data(X).subparts.tgt.m
export vlabel, elabel, vidx, eidx, src, tgt

# categorical accessors
ob(X::Sheaf) = ob(site(X))
hom(X::Sheaf) = hom(site(X))
export ob, hom

function acset(X::Sheaf{T,VIdx,EIdx,VLabel,ELabel}) where {T,VIdx,EIdx,VLabel,ELabel}
    PresheafACSet{VIdx, EIdx, VLabel, ELabel}
end
export acset

# type accessors
parameters(X::Sheaf) = typeof(X).parameters
export parameters

# display
function Base.show(io::IO, sheaf::Sheaf)
    println(io, "Sheaf over $(typeof(data(sheaf)))")
    pretty_tables(data(sheaf); 
                  autowrap = false, columns_width = 20, linebreaks = false, show_row_number = false)
end


# values
Base.values(X::Sheaf{T,Vi,Ei,Vx,Ex}) where {T,Vi,Ei,Vx,Ex} = (ob=Vx, hom=Ex)
# TODO is there a better name so we don't have to overload Base.values

# ACSet utilities

# ACCESSORS - PART ID

function getid(X::Sheaf{T,Vi,Ei,Vx,Ex}, x::Vi, only_first::Bool=true) where {T,Vi,Ei,Vx,Ex}
    if only_first
        findfirst(==(x), vidx(X).v)
    else
        findall(==(x), vidx(X).v)
    end
end

function getid(X::Sheaf{T,Vi,Ei,Vx,Ex}, x::Ei, only_first::Bool=true) where {T,Vi,Ei,Vx,Ex}
    if only_first
        findfirst(==(x), eidx(X).v)
    else
        findall(==(x), eidx(X).v)
    end
end

export getid

# get the ith Vi 
Base.getindex(X::Sheaf{T,Vi,Ei,Vx,Ex}, i::Int) where {T,Vi,Ei,Vx,Ex} = getindex(vidx(X), i)

# ACCESSORS VALUE CATEGORY

# TODO for sections, we may want to have a dictionary with the base value as the key and the set be the values. This mimics a section over a sheaf
function Base.get(X::Sheaf{T,Vi,Ei,Vx,Ex}, x::Vi) where {T,Vi,Ei,Vx,Ex}
    @match findfirst(==(x), vidx(X).v) begin
        ::Nothing => nothing
        i => get(vlabel(X), i, nothing)
    end
end

function Base.get(X::Sheaf{T,Vi,Ei,Vx,Ex}, x::Ei) where {T,Vi,Ei,Vx,Ex}
    @match findfirst(==(x), eidx(X).v) begin
        ::Nothing => nothing
        i => get(elabel(X), i, nothing)
    end
end

# Diagrammatic Accessors

# retrieves a Multicospan in the value category
function Cospan(X::Sheaf{T,Vi,Ei,Vx,Ex}, x::Vi) where {T,Vi,Ei,Vx,Ex}
    legs = getindex.(Ref(elabel(X)), findall(==(getid(X, x, true)), src(X).v))
    Cospan(legs...)
end

# retrieves a Multispan in the value category
function Span(X::Sheaf{T,Vi,Ei,Vx,Ex}, x::Vi) where {T,Vi,Ei,Vx,Ex}
    legs = getindex.(Ref(elabel(X)), findall(==(getid(X, x, true)), tgt(X).v))
    Span(legs...)
end

export Span, Cospan

# SETTERS

# sets the ith vertex label
function Base.setindex!(X::Sheaf{T,Vi,Ei,Vx,Ex}, y::Union{Missing,Vx}, i::Int) where {T,Vi,Ei,Vx,Ex}
    setindex!(vlabel(X), y, i)
end

# sets the ith edge label
function Base.setindex!(X::Sheaf{T,Vi,Ei,Vx,Ex}, y::Union{Missing,Ex}, row::Int, validate::Bool=true) where {T,Vi,Ei,Vx,Ex}
    # if the value is missing, set it
    ismissing(y) && return setindex!(elabel(X), y, i)
    # row = findfirst(==(y), elabel(X).v) # get row
    s = src(X).v[row]; t = tgt(X).v[row];
    # validation: check that codom(y)==s and dom(y)==t
    if validate
        dom(y) == vlabel(X).v[t] || error("Codomain")
        codom(y) == vlabel(X).v[s] || error("Domain")
    end

    setindex!(elabel(X), y, row)
end

# sets the ith edge label
function Base.setindex!(X::Sheaf{T,Vi,Ei,Vx,Ex}, y::Union{Missing,Vx}, x::Vi) where {T,Vi,Ei,Vx,Ex}
    @match findfirst(==(x), vidx(X).v) begin
        ::Nothing => nothing
        i => setindex!(vlabel(X), y, i)
    end
end

function Base.setindex!(X::Sheaf{T,Vi,Ei,Vx,Ex}, y::Union{Missing,Ex}, x::Ei) where {T,Vi,Ei,Vx,Ex}
    @match findfirst(==(x), eidx(X).v) begin
        ::Nothing => nothing
        i => setindex!(elabel(X), y, i)
    end
end

function Base.setindex!(X::Sheaf{T,Vi,Ei,Vx,Ex}, ::Nothing, i::Vi, cascading=false) where {T,Vi,Ei,Vx,Ex}
    setindex!(vidx(X), nothing, first(getid(X, i))) # TODO first
end

# TODO instead of removing data from the sheaf, we can say its missing
function remove!(X::Sheaf{S,DOb,DHom,LOb,LHom}, i::DOb, cascading=false, soft::Bool=true) where {S,DOb,DHom,LOb,LHom}
    soft && return setindex!(X, missing, i)
    @match getid(X,i) begin
        ::Nothing => error("$i")
        id => if cascading
            cascading_rem_parts!(data(X), :V, id)
        else 
            rem_parts!(data(X), :V, id)
        end
    end
end
export remove!

function remove!(X::Sheaf{S,DOb,DHom,LOb,LHom}, i::LOb, cascading=false, soft::Bool=true) where {S,DOb,DHom,LOb,LHom}
    @match getid(X, i) begin
        ::Nothing => error("$i")
        id && if soft end => setindex!(X, missing, id)
        id => if cascading
            cascading_rem_parts!(data(X), :V, id)
        else
            rem_parts!(data(X), :V, id)
        end
    end
end

# ADDERS

function add! end
export add!

function add!(X::Sheaf{T,Vi,Ei,Vx,Ex}, i::Vi) where {T,Vi,Ei,Vx,Ex}
    @match getid(X, i) begin
        ::Nothing => @match length(i) begin
            1 => begin
                Cospan(SIE(Interval(bot(i)), i), 
                       SIE(Interval(top(i)), i))
            end
            2 => begin
                cut = Int(sum(∂(i))/2)
                newcospan = cover(i, cut)
                newspan = limit(Cospan(X, Interval(cut))).cone
                add!(X, newcospan, newspan)
            end
            _ => error("not implemented")
        end
        id => id
    end
end

function add!(X::Sheaf{T,Vi,Ei,Vx,Ex}, i::Vi, x::Union{Vx, Missing}) where {T,Vi,Ei,Vx,Ex}
    # ismissing(x) && return setindex!(X, missing, i)
    @match get(X, i) begin
        ::Nothing => add_part!(X, :V, vidx=i, vlabel=x)
        ::Missing => setindex!(X, x, i)
        s => s # do nothing
    end
end

function add!(X::Sheaf{T,Vi,Ei,Vx,Ex}, i::Ei, x::Union{Ex, Missing}) where {T,Vi,Ei,Vx,Ex}
    @match get(X,i) begin
        ::Nothing => begin
            a=getid(X, dom(i)); b=getid(X,codom(i)); 
            # TODO does this have a missing?
            add_part!(X, :E, src=a, tgt=b, eidx=i, elabel=x)
        end
        ::Missing => nothing
        s => s
    end
end

function add!(X::Sheaf{T,Vi,Ei,Vx,Ex}, i::Multicospan, x::Multispan) where {T,Vi,Ei,Vx,Ex}
    apx = add!(X, apex(i), apex(x))
    vertices = map(zip(feet(i), feet(x))) do (idxft, valft)
        add!(X, idxft, valft)
    end
    edges = map(zip(legs(i), legs(x))) do (idxleg, valleg)
        add!(X, idxleg, valleg)
    end
end

function add!(X::Sheaf{T,Vi,Ei,Vx,Ex}, i::Multispan, x::Multicospan) where {T,Vi,Ei,Vx,Ex}
    apx = add!(X, apex(i), apex(x))
    vertices = map(zip(feet(i), feet(x))) do (idxft, valft)
        add!(X, idxft, valft)
    end
    edges = map(zip(legs(i), legs(x))) do (idxleg, valleg)
        add!(X, idxleg, valleg)
    end
end

# ------------------------------------------------------------------------------------ #
# ==================================================================================== #

# TODO we're only checking if the underlying interval exists. This is not quite the spirit of presheaves, where a set of values is parameterized by the underlying object.

# This is for combining results from active patterns
function (*)(x1::Union{Some{S1}, Nothing}, x2::Union{Some{S2}, Nothing}) where {S1,S2}
    @match (x1, x2) begin
        ::Tuple{Some, Some} => Some([x1.value, x2.value])
        _ => nothing
    end
end


function fetchid(X::Sheaf{S,DOb,DHom,LOb,LHom}, x::DOb) where {S,DOb,DHom,LOb,LHom}
    @match findfirst(==(x), vidx(X).v) begin
        kv && if isempty(kv) end => nothing
        kv => kv
    end
end

function fetchid(X::Sheaf{S,DOb,DHom,LOb,LHom}, x::DHom) where {S,DOb,DHom,LOb,LHom}
    @match findfirst(==(x), eidx(X).v) begin
        kv && if isempty(kv) end => nothing
        kv => kv
    end
end

# setindex!(X.data.subparts.vlabel.m, x, 2)
function checkid(X::Sheaf{S,DOb,DHom,LOb,LHom}, x::DOb) where {S,DOb,DHom,LOb,LHom}
    # select `V.id` where `V.idx == x` 
    @match findall(==(x), vidx(X).v) begin
        kv && if isempty(kv) end => nothing
        # TODO this needs to be fixed. should be checking if specific values are empty
        kv && if any(ismissing, get.(Ref(X), kv)) end => nothing
        kv => Some(kv)
    end
end

function checkid(X::Sheaf{S,DOb,DHom,LOb,LHom}, x::DHom) where {S,DOb,DHom,LOb,LHom}
    @match findall(==(x), eidx(X).v) begin
        kv && if isempty(kv) end => nothing
        kv => Some(kv)
    end
end

export fetchid, checkid

add_part!(X::Sheaf, kw...) = add_part!(data(X), kw...)
export add_part!


@active IdExists(X) begin checkid(X...) end

# TODO I'd prefer to output a labeled graph so the shape is preserved
# TODO ACSet should define queries
@active Fetch(X) begin
    sheaf = X[1]
    @match X[2] begin
        x::Interval => checkid(sheaf, x) # might return the part id of the interval
        x::StrictIntervalEmbedding => checkid(sheaf, dom(x)) * checkid(sheaf, codom(x))
        x::Multicospan => Some(ComponentArray(
            V=(apex=fetchid(sheaf, apex(x)),
               feet=(left=fetchid(sheaf, leftfoot(x)),
                     right=fetchid(sheaf, rightfoot(x)))),
            E=(left=fetchid(sheaf, leftleg(x)),
               right=fetchid(sheaf, rightleg(x)))))
        _ => nothing
    end
end

export IdExists, Fetch

# 1. No DOb, then add_part
# 2. if there is a value DOb but LOb::Missing, then setindex!

export add_data!

# if the ID exists, then return it. Otherwise, add the (i=>x) pair.
function add_data!(X::Sheaf{S,DOb,DHom,LOb,LHom}, 
        i::DOb, 
        x::Union{Missing,LOb}) where {S,DOb,DHom,LOb,LHom}
    @match (X, i) begin
        IdExists(id) => id
        _ => add_part!(X, :V, vidx=i, vlabel=x)
    end
end

# get the cospan in the underlying category
# eidx(sheaf).v
# findall(==(first(getid(sheaf,Interval(2)))

# given an element from the underlying data, 
function add_data!(X::Sheaf{S,DOb,DHom,LOb,LHom}, i::DOb) where {S,DOb,DHom,LOb,LHom}
    @match (X,i) begin
        IdExists(id) => id
        _ => begin
            cut = Int(sum(∂(i))/2) 
            # TODO ^ need a more principled way of calculating this.
            newcospan = cover(i, cut)
            newspan = limit(Cospan(X, Interval(cut))).cone
            add_data!(X, newcospan, newspan)
        end
    end
end

# if the ID exists, then return it. Otherwise, retrieve the src/tgt IDs associated to the edge.
function add_data!(X::Sheaf{S,DOb,DHom,LOb,LHom}, i::DHom, x::Union{LHom,Missing}) where {S,DOb,DHom,LOb,LHom}
    @match (X, i) begin
        IdExists(id) => id 
        Fetch([src,tgt]) => add_part!(X, :E, eidx=i, elabel=x, src=only(src), tgt=only(tgt))
        _ => error("Error adding $i and $x: Maybe the source and target do not exist!")
    end
end

# if the Cospan has all of its components in the sheaf, then return it.
function add_data!(X::Sheaf{S,DOb,DHom,LOb,LHom}, 
        i::Multicospan, 
        x::Multispan) where {S,DOb,DHom,LOb,LHom}
    @match (X, i) begin
        _ => begin
            apx=add_data!(X, apex(i), apex(x))
            vs = map(zip(feet(i), feet(x))) do (j, y)
                add_data!(X, j, y)
            end
            es = map(zip(legs(i), legs(x))) do (j, y)
                add_data!(X, j, y)
            end
            ComponentArray(V=(apex=apx,feet=(left=vs[1], right=vs[2])),
                           E=(left=es[1], right=es[2]))
        end 
    end
end
# function add_data!(X::Sheaf{S,DOb,DHom,LOb,LHom}, 
#         i::Multispan, 
#         x::Multicospan) where {S,DOb,DHom,LOb,LHom}
#     @match (X, i) begin
#         _ => begin
#             apx=add_data!(X, apex(i), apex(x))
#             vs = map(zip(feet(i), feet(x))) do (j, y)
#                 add_data!(X, j, y)
#             end
#             es = map(zip(legs(i), legs(x))) do (j, y)
#                 add_data!(X, j, y)
#             end
#             ComponentArray(V=(apex=apx,feet=(left=vs[1], right=vs[2])),
#                            E=(left=es[1], right=es[2]))
#         end 
#     end
# end

# without knowing the underlying data
function add_data!(X::Sheaf, spans::AbstractArray{Multicospan{Ob,Hom,K}}) where {Ob,Hom,K}
    foreach(enumerate(spans)) do (t,span)
        # apex
        new_apex = add_part!(X, :V, vlabel=apex(span), vidx=Interval(t,t+1))
        # add vertices
        new_vertices = map(enumerate(feet(span))) do (k, foot)
            add_part!(X, :V, vlabel=foot, vidx=Interval(t+k-1))
        end
        # add legs
        foreach(enumerate(legs(span))) do (k, leg)
            add_part!(X, :E, 
                      eidx = SIE(Interval(t+k-1), Interval(t,t+1)), elabel = leg, 
                      src=vs[k], tgt=new_apex)
        end
    end
end

# we should add sections!
function add_data!(X::Sheaf, spans::AbstractArray{Multispan{Ob,Hom,K}}) where {Ob,Hom,K}
    foreach(enumerate(spans)) do (t, span)
        # add apex
        the_apex = add_part!(X, :V, vlabel = apex(span), vidx = Interval(t, t+1))
        # TODO this is where the duplicate vertex would be added
        vs = map(enumerate(feet(span))) do (k, foot)
            add_part!(X, :V, vlabel = foot, vidx = Interval(t+k-1))
        end
        # add legs
        foreach(enumerate(legs(span))) do (k, leg)
            add_part!(X, :E, elabel = leg, 
                      eidx = SIE(Interval(t+k-1), Interval(t, t+1)), 
                      src = vs[k], tgt = the_apex)
        end
    end
end
# The Sheaf knows about the Functor, and the functor knows about the Category.
# equalizer(d::ParallelPair{Interval{T}, Interval{T}, SIE{T}}) where {T<:Number} = dom(d)


# initialize a sheaf of sheap n with missing data
function initialize!(X, n::Int)
    
    if n < 0
        throw(ArgumentError("The parameter 'n' must be a non-negative integer. Received n = $n."))
    end
    
    for i in 1:n
        if i == 1
            add!(X,Interval(i),missing)
        elseif i <= n
            add!(X,Interval(i),missing)
            add!(X,Interval(i-1,i),missing)
            add!(X,SIE(Interval(i-1),Interval(i-1,i)),missing)
            add!(X,SIE(Interval(i),Interval(i-1,i)),missing)
        end
    end
end
export initialize!
        
    

# Version for an Int
function initialize!(X, n::Int)
    if n < 0
        throw(ArgumentError("The parameter 'n' must be a non-negative integer. Received n = $n."))
    end
    initialize!(X, 1:n)  # Call the iterable version with 1:n as the range
end

# Version for an iterable
function initialize!(X, time)
    prev = nothing  # Variable to keep track of the previous time
    
    for t in time
        if prev === nothing  # current t is the first time datum
            add!(X, Interval(t), missing)
        else
            add!(X, Interval(t), missing)
            add!(X, Interval(prev, t), missing)
            add!(X, SIE(Interval(prev), Interval(prev, t)), missing)
            add!(X, SIE(Interval(t), Interval(prev, t)), missing)
        end
        prev = t  # Update prev to the current element
    end
end
export initialize!
