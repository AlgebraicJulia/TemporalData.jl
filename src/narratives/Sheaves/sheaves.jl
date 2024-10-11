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

# This is for combining results from active patterns
function (*)(x1::Union{Some{S1}, Nothing}, x2::Union{Some{S2}, Nothing}) where {S1,S2}
    @match (x1, x2) begin
        ::Tuple{Some, Some} => Some([x1.value, x2.value])
        _ => nothing
    end
end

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
        data = PresheafACSet{ob(site), hom(site), 
                             Union{A, Missing}, Union{ACSetTransformation, Missing}}()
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
parameters(X::Sheaf) = typeof(X).parameters |> collect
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

# ####################################################
# ACSet Utilities
#
# - diagrammatic accessors
# - getters
# - setters
# - removers
# - mergers
# ####################################################

# ####################################################
# GETTERS - Diagrams
#
# Returns diagrams
# ####################################################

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

# ####################################################
# GETTERS - PART ID
#
# returns part IDs.
# ####################################################

"""
Given an object in the index category, this returns its corresponding part id
"""
function getid end
export getid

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

# get the ith Vi 
function Base.getindex(X::Sheaf{T,Vi,Ei,Vx,Ex}, i::Int) where {T,Vi,Ei,Vx,Ex}
    getindex(vidx(X), i)
end

function Base.getindex(X::Sheaf, range::UnitRange{T}) where T
    get(X, Interval(range))
end

function Base.getindex(X::Sheaf, dom::UnitRange{T}, codom::UnitRange{T}) where T
    get(X, SIE(Interval(dom), Interval(codom)))
end

Base.getindex(X::Sheaf, t::T) where T = get(X, t)

# ####################################################
# GETTERS - VALUE CATEGORY
#
# returns elements in the value category
# ####################################################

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

# ####################################################
# SETTERS
# ####################################################

# sets the ith vertex label
function Base.setindex!(X::Sheaf{T,Vi,Ei,Vx,Ex}, y::Union{Missing,Vx}, 
        i::Int) where {T,Vi,Ei,Vx,Ex}
    setindex!(vlabel(X), y, i)
end

# sets the ith edge label
function Base.setindex!(X::Sheaf{T,Vi,Ei,Vx,Ex}, y::Union{Missing,Ex}, row::Int, 
        validate::Bool=true) where {T,Vi,Ei,Vx,Ex}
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

# TODO we're only checking if the underlying interval exists. This is not quite the spirit of presheaves, where a set of values is parameterized by the underlying object.

function checkid(X::Sheaf{S,DOb,DHom,LOb,LHom}, x::DOb) where {S,DOb,DHom,LOb,LHom}
    # select `V.id` where `V.idx == x` 
    @match findall(==(x), vidx(X).v) begin
        kv && if isempty(kv) end => nothing
        # TODO this needs to be fixed. should be checking if specific values are empty
        kv && if any(ismissing, getindex.(Ref(X), kv)) end => nothing
        kv => Some(kv)
    end
end

function checkid(X::Sheaf{S,DOb,DHom,LOb,LHom}, x::DHom) where {S,DOb,DHom,LOb,LHom}
    @match findall(==(x), eidx(X).v) begin
        kv && if isempty(kv) end => nothing
        kv => Some(kv)
    end
end

export checkid

@active IdExists(X) begin checkid(X...) end

export IdExists

# ####################################################
# ADDERS
# ####################################################

add_part!(X::Sheaf, kw...) = add_part!(data(X), kw...)
export add_part!

function add! end
export add!

"""
Adds a given index-value pair to a sheaf
"""
function add!(X::Sheaf{T,Vi,Ei,Vx,Ex}, i::Vi, x::Union{Vx, Missing}) where {T,Vi,Ei,Vx,Ex}
    ismissing(x) && return setindex!(X, missing, i)
    @match get(X, i) begin
        ::Nothing => add_part!(X, :V, vidx=i, vlabel=x)
        ::Missing => setindex!(X, x, i)
        s => s # do nothing
    end
end

"""
Adds a given index-value pair (edges) to a sheaf
"""
function add!(X::Sheaf{T,Vi,Ei,Vx,Ex}, i::Ei, x::Ex) where {T,Vi,Ei,Vx,Ex}
    @match get(X,i) begin
        ::Nothing => begin
            srcid=getid(X, dom(i)); tgtid=getid(X,codom(i));
            add_part!(X, :E, src=srcid, tgt=tgtid, eidx=i, elabel=x)
        end
        ::Missing => nothing
        s => s
    end
end

"""
Checks if there is a value over the given index. If not, guesses it.
"""
function add!(X::Sheaf{T,Vi,Ei,Vx,Ex}, i::Vi) where {T,Vi,Ei,Vx,Ex}
    @match getid(X,i) begin # TODO use getid
        ::Nothing => begin
            cut = Int(sum(∂(i))/2) 
            # TODO ^ need a more principled way of calculating this.
            newcospan = cover(i, cut)
            newspan = limit(Cospan(X, Interval(cut))).cone
            add!(X, newcospan, newspan)
        end
        id => id
    end
end

# if the Cospan has all of its components in the sheaf, then return it.
function add!(X::Sheaf{T,Vi,Ei,Vx,Ex}, i::Multicospan, x::Multispan) where {T,Vi,Ei,Vx,Ex}
    add!(X, apex(i), apex(x));
    foreach(zip(feet(i), feet(x))) do (j, y)
        add!(X, j, y)
    end
    foreach(zip(legs(i), legs(x))) do (j, y)
        add!(X, j, y)
    end
end

# if the Cospan has all of its components in the sheaf, then return it.
function add!(X::Sheaf{T,Vi,Ei,Vx,Ex}, i::Multispan, x::Multicospan) where {T,Vi,Ei,Vx,Ex}
    add!(X, apex(i), apex(x));
    foreach(zip(feet(i), feet(x))) do (j, y)
        add!(X, j, y)
    end
    foreach(zip(legs(i), legs(x))) do (j, y)
        add!(X, j, y)
    end
end

# The Sheaf knows about the Functor, and the functor knows about the Category.
# equalizer(d::ParallelPair{Interval{T}, Interval{T}, SIE{T}}) where {T<:Number} = dom(d)

# ####################################################
# REMOVERS
# ####################################################

function remove! end
export remove!

# TODO instead of removing data from the sheaf, we can say its missing
function remove!(X::Sheaf{S,DOb,DHom,LOb,LHom}, i::DOb, 
        cascading::Bool=false, soft::Bool=true) where {S,DOb,DHom,LOb,LHom}
    soft && return setindex!(X, missing, i)
    @match (X, i) begin
        IdExists(id) => cascading ? cascading_rem_parts!(data(X), :V, id) : rem_parts!(data(X), :V, id)
        _ => error("$i")
    end
end

function remove!(X::Sheaf{S,DOb,DHom,LOb,LHom}, i::LOb, 
        cascading::Bool=false, soft::Bool=true) where {S,DOb,DHom,LOb,LHom}
    @match get(X, i) begin
        ::Nothing => error("$i")
        id && if soft end => setindex!(X, missing, id)
        id => cascading ? cascading_rem_parts!(data(X), :V, id) : rem_parts!(data(X), :V, id)
    end
end


