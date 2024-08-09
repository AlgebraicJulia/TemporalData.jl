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

add_part!(X::Sheaf, kw...) = add_part!(data(X), kw...)
export add_part!

function add_data!(X::Sheaf, spans::AbstractArray{Multispan{Ob,Hom,K}}) where {Ob,Hom,K}
  foreach(enumerate(spans)) do (t, span)
    # add apex
    apx = add_part!(X, :V, vlabel = apex(span), vidx = Interval(t,t+1))
    # add feet
    # TODO this is where the duplicate vertex would be added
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

# The Sheaf knows about the Functor, and the functor knows about the Category.
# equalizer(d::ParallelPair{Interval{T}, Interval{T}, SIE{T}}) where {T<:Number} = dom(d)

