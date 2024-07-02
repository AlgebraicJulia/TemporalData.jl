module SheafSite

export AbstractSheaf, AbstractSection, Sheaf, DataSheaf, Section, sheaf, domain, value, functor

# AlgebraicJulia dependencies
using Catlab
import Catlab: functor
import Catlab.CategoricalAlgebra.Categories: CatSize
import Catlab.Theories: dom, codom, id, ob, hom
import Catlab.CategoricalAlgebra: legs, apex, feet, colimit, limit

# other dependencies
using DataStructures

using ...IntervalSite

import Base: ∈

abstract type AbstractSheaf end

# @sheaf MySheaf : DiscreteTime → 
function sheaf_impl(head,body) 
  # parse
  (sheaf, site, target) = @matchast head quote
      $sheaf : $site → $target => (sheaf, site, target)
      $sheaf : $site --> $target => (sheaf, site, target)
    _ => nothing
  end
  
end

# The Sheaf knows about the Functor, and the functor knows about the Category.
equalizer(d::ParallelPair{Interval{T}, Interval{T}, SIE{T}}) where {T<:Number} = dom(d)

""" This must be implemented for every functor """
iscontravariant(F::Functor) = false

struct ExceptionFunctorSheafMismatch{S<:Category{T where T}} <: Exception
  site::S
  functor::Functor
end

Base.showerror(io::IO, e::ExceptionFunctorSheafMismatch) = print(io, "Underlying category of site $(e.site) disagrees with the domain of $(e.functor)")

struct ExceptionFunctorCovariance <: Exception
  functor::Functor
end
Base.showerror(io::IO, e::ExceptionFunctorCovariance) = print(io, "Functor $(e.functor) needs to be covariant")

struct ExceptionFunctorContravariance <: Exception
  functor::Functor
end
Base.showerror(io::IO, e::ExceptionFunctorContravariance) = print(io, "Functor $(e.functor) needs to be contravariant")


""" A sheaf is a Set-valued functor on a site """
struct Sheaf{S<:Category{T where T}, F<:Functor} <: AbstractSheaf
  site::S
  functor::F
  function Sheaf(site::S, functor::F) where {S,F}
    validateSite(site, functor)   
    new{S,F}(site, functor)
  end
  # a set of spans consist of observables
  # whose legs agree.
end

function validateSite(site::S, functor::F) where {S,F}
  category(site) == dom(functor) || throw(ExceptionFunctorSheafMismatch(site, functor))
  iscontravariant(functor) || throw(ExceptionFunctorContravariance(functor))
end
# XXX this is duplicated from jpf/sheaves, but this is defined over sites rather than categories

# The site determines the category and the way the covers behave. If we have a
# bunch of time-varying data, it means we already have a sheaf, the sections of
# which are the data we have. 

# accessors
site(X::Sheaf) = X.site
functor(X::Sheaf) = X.functor
coverage(X::Sheaf) = coverage(site(X))
ob(X::Sheaf) = ob(site(X))
dom(X::Sheaf) = dom(functor(X))
codom(X::Sheaf) = codom(functor(X))

# display
Base.show(io::IO, sheaf::Sheaf{S,F}) where {S,F} =
print(io, "$(typeof(functor(sheaf)).name.name): $(site(sheaf)) → $(codom(functor(sheaf)).name.name)")

struct DataSheaf{S} <: AbstractSheaf
  site::S
  data::ACSet
  function DataSheaf(site::S, data::ACSet) where S
    # check if S is a site
    new{S}(site, data)
  end
  # this will assume that the data is being fed in as a sequence of instances
  # function DataSheaf(site::S, data::Vector{X}) where {X,S}
  #   new{Int,X,S}(site, pairs(data))
  # end
end

site(X::DataSheaf) = X.site
data(X::DataSheaf) = X.data

ob(X::DataSheaf) = ob(site(X))
hom(X::DataSheaf) = hom(site(X))

Base.show(X::DataSheaf, io::IOBuffer) = print(io, "$(site(X))")

# struct FData <: Functor{C<:Cat,FinSets} end
# dom(::FData) = C
# codom(::FData) = FinSets
# do_ob_map(::FData, x) = x
# do_hom_map(::FData, f) = f

# struct FConstant <: Functor{C<:Cat, D<:Cat} end
# dom(::FConstant) = C
# codom(::FConstant) = D
# do_ob_map(::FConstant, x) = x
# do_hom_map(::FConstant, f) = id(x)

# struct ConstantSheaf{S,F<:Functor} <: AbstractSheaf
#   site::S,
#   functor::F
#   struct ConstantSheaf(site, F::Functor) end
# end

# struct Cosheaf{S<:AbstractSite, F<:Functor} <: AbstractSheaf
#   site::S
#   functor::F
#   function Cosheaf(site::S, functor::F) where {S,F}
#     category(site) == dom(functor) || throw(ExceptionFunctorSheafMismatch(site, functor))
#     iscontravariant(functor) == false || throw(ExceptionFunctorCovariant(functor))
#     new{S,F}(site, functor)
#   end
# end

# SECTION
#########

abstract type AbstractSheaf end

abstract type AbstractSection end
### TODO abstract section is not exported in jpf/sheaves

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
