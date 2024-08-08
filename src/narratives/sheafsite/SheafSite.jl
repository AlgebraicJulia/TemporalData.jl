module SheafSite

# AlgebraicJulia dependencies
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

using ...IntervalSite
import ...IntervalSite: site

import Base: ∈, *, get, getindex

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

Base.getindex(sheaf::X, range::UnitRange{T}) where {X<:AbstractSheaf, T} = get(sheaf, Interval(range)) 

function Base.getindex(sheaf::X, codom::UnitRange{T}, dom::UnitRange{T}) where {X<:AbstractSheaf, T}
  get(sheaf, StrictIntervalEmbedding(Interval(codom), Interval(dom)))
end

add_part!(X::Sheaf, kw...) = add_part!(data(X), kw...)
export add_part!

function add_data!(X::Sheaf, spans::AbstractArray{Multispan{Ob,Hom,K}}) where {Ob,Hom,K}
  foreach(enumerate(spans)) do (t, span)
    # add apex
    apx = add_part!(X, :V, vlabel = apex(span), vidx = Interval(t,t+1))
    # add feet
    vs = map(enumerate(feet(span))) do (k, foot)
      add_part!(X, :V, vlabel = foot, vidx = Interval(t+k-1))
    end
    # add legs
    foreach(enumerate(legs(span))) do (k, leg)
      add_part!(X, :E, elabel = leg, eidx = SIE(Interval(t+k-1), Interval(t,t+1)), src = vs[k], tgt = apx)
    end
  end
end
export add_data!

# TODO move to Section
# also what if the index is the same type as the ob
function get(X::Sheaf, val) where Sheaf <: AbstractSheaf
  @match val begin
    # if val is an interval, get its corresponding vertex label
    ::ob(X) => getindex.(Ref(vlabel(X)), incident(data(X), val, :vidx))
    # if val is an SIE, get its corresponding edge label
    ::hom(X) => getindex.(Ref(elabel(X)), incident(data(X), val, :eidx))
    # if val is a graph, get its underlying vertex
    ::values(X).ob => getindex.(Ref(vidx(X)), incident(data(X), val, :vlabel))
    # if val is a graph hom, get its underlying edge
    ::values(X).hom => getindex.(Ref(eidx(X)), incident(data(X), val, :elabel))
    _ => nothing
  end
end
export get

# return the multispan
# function _get(X::Sheaf, span::Multispan{Ob,Hom,K}) where {Ob, Hom, K}
#     # get index underlying apex
#     get(X, apex(span))
# end

# TODO this just relies on the apex
function getindex(X::Sheaf, cospan::Multicospan{Ob,Hom,K}) where {Ob,Hom,K}
  apexids = incident(data(X), apex(cospan), :vidx)
  legs = getindex.(Ref(data(X).subparts.elabel) 
                    ,incident(data(X), apexids, :tgt)[1])
  Cospan(legs...)
end
export getindex

function getindex(X::Sheaf, span::Multispan{Ob,Hom,K}) where {Ob,Hom,K}
  apexids = incident(data(X), apex(span), :vidx)
  legs = getindex.(Ref(data(X).subparts.elabel)
                    ,incident(data(X), apexids, :tgt)[1])
  # Span(_legs...) 
  legs
end

# function getindex!(X::Sheaf, c::Cospan) where Sheaf <: AbstractSheaf

# function getindex!(X::Sheaf, val::Interval) where Sheaf <: AbstractSheaf
    # apexids = incidenti.(Ref(data(X)), , Ref(:vidx))
# end

# # TODO just use Cospan, no need for shapes
function getindex!(X::Sheaf, val::Cospan) where Sheaf <: AbstractSheaf
  # get id of apex
  apexids, the_apex = (incident(data(X), apex(val), :vidx), get(X, apex(val)))
  # get legs
  legids, legs = @match incident(data(dtg), apexids, :tgt) begin
      xs => (xs, getindex.(Ref(data(dtg).subparts.elabel), xs[1]))
    _ => nothing
  end
  legs
  # Cospan(legs...)
end

# The Sheaf knows about the Functor, and the functor knows about the Category.
equalizer(d::ParallelPair{Interval{T}, Interval{T}, SIE{T}}) where {T<:Number} = dom(d)

end
