module Sections

export AbstractSection, Section, Restriction

using Catlab

# other dependencies
using MLStyle, MLStyle.Modules.AST
using DataStructures

abstract type AbstractSection end

##getindex(X::DataSheaf, domain::D) where {X,D} = 
## getindex(X::F, i::Interval) where F<:DataSheaf = getindex.(Ref(data(X)), lower(i))
#getindex(X::DataSheaf, i::Interval) = map(k -> getfield(X, :data)[k], lower(i))

"""

A section is a sheaf-theoretical accessor
"""
struct Section{X<:AbstractSheaf,D,V} <: AbstractSection
  sheaf::X
  domain::D
  value::V
  function Section(sheaf::X, domain::D) where {X,D<:Interval}
    values = getindex(sheaf, domain)
    new{X,D, typeof(values)}(sheaf, domain, values)
  end
end
# XXX This is duplicated from jpf/sheaves, but defined over our site-based sheaves

# accessors
sheaf(s::Section) = s.sheaf
domain(s::Section) = s.domain
value(s::Section) = s.value
functor(s::Section) = functor(sheaf(s))

# display
Base.show(io::IO, s::Section) = print(io, "$(value(s))\n  ⇑  \n$(domain(s))")

# for acset sheaves
Section(X::ACSetSheaf, x) = 

# X[findall(X[:,:src] .== 2 .&& X[:, :tgt] .== 3), :elabel)
edges = incident(X, Interval(2), :vtime)


# dom(X::DataSheaf{K,V,S}) where {K,V,S} = S
# codom(X::DataSheaf{K,V,S}) where {K,V,S} = V
# do_ob_map(X::DataSheaf{K,V,S}, U) where {K,V,S} = Section(X, U)
# do_hom_map(X::DataSheaf{K,V,S}, f::Hom) where {K,V,S} = Restriction() 

struct Restriction{X,D,V}
  src::Section{X,D,V}
  tgt::Section{X,D,V}
  function Restriction(src::Section{X,D,V}, tgt::Section{X,D,V}) where {X,D,V}
      new{X,D,V}(src, tgt)
  end
  function Restriction(sheaf::X, f::Hom) where {X<:AbstractSheaf,Hom}
    D, V = ob(sheaf), Graph 
    new{X,D,V}(Section{X,D,V}.(Ref(sheaf), [codom(f), dom(f)])...)
  end
end

"""    restrict(X::AbstractSheaf, s::Section, f::Hom) where Hom

If you supply a wrapped section, you should get a back a wrapped section.
"""
function restrict(s::Section, f::Hom) where Hom
  Section(sheaf(s), dom(f), do_hom_map(functor(s), f)(value(s)))
end
# TODO This is duplicated from jpf/sheaves
""" Infix operator for restrict """
(|)(s::Section, f::Hom) where Hom = restrict(s, f)

function extend(cover::AbstractCover, sections::Section) end

# error
struct ExceptionObjectNotInSite{T,S} <: Exception
  object::T
  site::S
end

Base.show(io::IO, e::ExceptionObjectNotInSite) = print(io, "$(e.object) is not in $(e.site)")



end
