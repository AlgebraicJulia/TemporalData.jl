using Catlab
import Catlab: functor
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
using ...IntervalSite: top, bot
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
    data::PresheafACSet{VIdx,EIdx,VLabel,ELabel}
    #
    function Sheaf(site::T, ::Type{A}) where {T,A<:ACSet}
        data = PresheafACSet{ob(site), hom(site), A, ACSetTransformation}()
        new{T, ob(site), hom(site), A, ACSetTransformation}(site, data)
    end
end
export Sheaf

# accessors
site(X::Sheaf) = X.site
data(X::Sheaf) = X.data

vlabel(X::Sheaf) = data(X).subparts.vlabel
elabel(X::Sheaf) = data(X).subparts.elabel
vidx(X::Sheaf) = data(X).subparts.vidx
eidx(X::Sheaf) = data(X).subparts.eidx

# categorical accessors
ob(X::Sheaf) = ob(site(X))
hom(X::Sheaf) = hom(site(X))

export site, data, vlabel, elabel, vidx, eidx, ob, hom

# values
Base.values(X::Sheaf{T,Vi,Ei,Vx,Ex}) where {T,Vi,Ei,Vx,Ex} = (ob=Vx, hom=Ex)
# TODO is there a better name so we don't have to overload Base.values

function acset(X::Sheaf{T,VIdx,EIdx,VLabel,ELabel}) where {T,VIdx,EIdx,VLabel,ELabel}
    PresheafACSet{VIdx, EIdx, VLabel, ELabel}
end
export acset

# type accessors
parameters(X::Sheaf) = typeof(X).parameters
export parameters

# display
function Base.show(io::IO, sheaf::Sheaf)
  print(io, "Sheaf over $(data(sheaf))")
  pretty_tables(data(sheaf); autowrap = false, columns_width = 20, linebreaks = false, show_row_number = false)
end

add_part!(X::Sheaf, kw...) = add_part!(data(X), kw...)
export add_part!

# returns the IDs
function add_data!(X::Sheaf{S,Ob,Hom,VOb,VHom}, dv::Tuple{Ob,VOb}) where {S,Ob,Hom,VOb,VHom}
    # check if it exists
    id = X.data.subparts.vidx.m
    add_part!(X, :V, vidx=dv[1], vlabel=dv[2])
end
# FIXME

function add_data!(X::Sheaf{S,Ob,Hom,VOb,VHom},
                   dv::Tuple{Hom,VHom}) where {S,Ob,Hom,VOb,VHom}
    # get ID
    map(∂(first(dv))) do (bot, top)
        filter(x -> x[2] == first(dv), X.data.subparts.vidx.m)
    end
    id_obs = filter(x->x[2]==fv[1], X.data.subparts.vidx.m)
    add_part!(X, :E, eidx=dv[1], elabel=dv[2], src=0, tgt=0)
end

# function add_data!(X::Sheaf{S,Ob,Hom,VOb,VHom},
#                     dv::Tuple{Multispan{Ob,Hom,K}, 
#                               Multicospan{VOb,VHom,L}}) where {S,Ob,Hom,VOb,VHom,K,L}
#     map(dv) do (span, cospan)
#         ...
#     end
# end

# TODO we're only checking if the underlying interval exists. This is not quite the spirit of presheaves, where a set of values is parameterized by the underlying object.

function fetchid(X::Sheaf{S,DOb,DHom,LOb,LHom}, x::DOb) where {S,DOb,DHom,LOb,LHom}
    @match filter(u->u[2]==x, X.data.subparts.vidx.m) begin
        kv && if isempty(kv) end => nothing
        kv => collect(keys(kv))
    end
end

function fetchid(X::Sheaf{S,DOb,DHom,LOb,LHom}, x::DHom) where {S,DOb,DHom,LOb,LHom}
    @match filter(u->u[2]==x, X.data.subparts.eidx.m) begin
        kv && if isempty(kv) end => nothing
        kv => collect(keys(kv))
    end
end

function checkid(X::Sheaf{S,DOb,DHom,LOb,LHom}, x::DOb) where {S,DOb,DHom,LOb,LHom}
    @match filter(u->u[2]==x, X.data.subparts.vidx.m) begin
        kv && if isempty(kv) end => nothing
        kv => Some(collect(keys(kv)))
    end
end

function checkid(X::Sheaf{S,DOb,DHom,LOb,LHom}, x::DHom) where {S,DOb,DHom,LOb,LHom}
    @match filter(u->u[2]==x, X.data.subparts.eidx.m) begin
        kv && if isempty(kv) end => nothing
        kv => Some(collect(keys(kv)))
    end
end

export fetchid, checkid

# @active IdExists(X) let out=fetchid(X[1],X[2]); out === nothing ? out : Some(out) end

@active IdExists(X) begin checkid(X[1], X[2]) end

# @active IdExists(X) begin
#     @match checkid(X[1], X[2]) begin
#         ::Nothing => nothing
#         x => Some(x)
#     end
# end

# TODO I'd prefer to output a labeled graph so the shape is preserved
# TODO ACSet should define queries
@active Fetch(X) begin
    sheaf = X[1]
    @match X[2] begin
        x::Interval => checkid(sheaf, x)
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

# @active Fetch(X) begin
#     @match X[2] begin
#         x::StrictIntervalEmbedding => Some([fetchid(X[1], dom(x)), fetchid(X[1], codom(x))])
#         x::Multicospan => Some(ComponentArray(
#             V=(apex=fetchid(X[1], apex(x)),
#                feet=(left=fetchid(X[1], feet(x)[1]), right=fetchid(X[1], feet(x)[2]))),
#             E=(left=fetchid(X[1], legs(x)[1]), right=fetchid(X[1], legs(x)[2]))))
#         _ => nothing
#     end
# end

export IdExists, Fetch

# if the ID exists, then return it. Otherwise, add the (i=>x) pair.
function add_data!(X::Sheaf{S,DOb,DHom,LOb,LHom}, i::DOb, x::LOb) where {S,DOb,DHom,LOb,LHom}
    @match (X, i) begin
        IdExists(id) => id
        _ => add_part!(X, :V, vidx=i, vlabel=x)
    end
end

# if the ID exists, then return it. Otherwise, add the (i=>Slice(x)) pair.
# TODO add a Slice
function add_data!(X::Sheaf{S,DOb,DHom,LOb,LHom}, i::DOb, x::Slice{T}) where {S,T,DOb,DHom,LOb,LHom}
    x.apex.slice
end

# given an element from the underlying data, 
function add_data!(X::Sheaf{S,DOb,DHom,LOb,LHom}, i::DOb) where {S,DOb,DHom,LOb,LHom}
    @match (X,i) begin
        IdExists(id) => id
        _ => begin
            cover = Cospan(SIE(Interval(bot(i), bot(i)+1), i),
                           SIE(Interval(bot(i)+1, top(i)), i))
            cut = limit(cover)
            span = Span(SIE(cut, Interval(bot(cut)-1, bot(cut))),
                        SIE(cut, Interval(bot(cut), top(cut)+1)))
            labelcospan = get(X, span)
            # TODO we need to specify how this limit works. right
            # now we get a 16 vertex graph for two 4 vertex graphs
            # labelcospan
            add_data!(X, cover, limit(labelcospan).cone)
        end
    end
end

# if the ID exists, then return it. Otherwise, retrieve the src/tgt IDs associated to the edge.
function add_data!(X::Sheaf{S,DOb,DHom,LOb,LHom}, i::DHom, x::LHom) where {S,DOb,DHom,LOb,LHom}
    @match (X, i) begin
        IdExists(id) => id 
        Fetch([src,tgt]) => add_part!(X, :E, eidx=i, elabel=x, src=only(src), tgt=only(tgt))
    end
end

# if the Cospan has all of its components in the sheaf, then return it.
function add_data!(X::Sheaf{S,DOb,DHom,LOb,LHom}, i::Multicospan, x::Multispan) where {S,DOb,DHom,LOb,LHom}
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

function add_data!(X::Sheaf{S,DOb,DHom,LOb,LHom}, i::Multispan, x::Multicospan) where {S,DOb,DHom,LOb,LHom}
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
export add_data!
# The Sheaf knows about the Functor, and the functor knows about the Category.
# equalizer(d::ParallelPair{Interval{T}, Interval{T}, SIE{T}}) where {T<:Number} = dom(d)
