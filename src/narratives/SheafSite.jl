using Catlab
import Catlab: functor
import Catlab.CategoricalAlgebra.Categories: CatSize
import Catlab.Theories: dom, codom, id, ob, hom
import Catlab.CategoricalAlgebra: legs, apex, feet, colimit, limit

import Base: ∈

function sheaf_impl(head, body)
 
end

# The Sheaf knows about the Functor, and the functor knows about the Category.
equalizer(d::ParallelPair{Interval{T}, Interval{T}, SIE{T}}) where {T<:Number} = dom(d)

""" This must be implemented for every functor """
iscontravariant(F::Functor) = false

struct ExceptionFunctorSheafMismatch <: Exception
  site::AbstractSite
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
struct Sheaf{S<:AbstractSite, F<:Functor} <: AbstractSheaf
  site::S
  functor::F
  function Sheaf(site::S, functor::F) where {S,F}
    category(site) == dom(functor) || throw(ExceptionFunctorSheafMismatch(site, functor))
    iscontravariant(functor) || throw(ExceptionFunctorContravariance(functor))
    new{S,F}(site, functor)
  end
end
# XXX this is duplicated from jpf/sheaves, but this is defined over sites rather than categories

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

struct FConstant <: Functor{C<:Cat, D<:Cat} end
dom(::FConstant) = C
codom(::FConstant) = D
do_ob_map(::FConstant, x) = x
do_hom_map(::FConstant, f) = id(x)

struct ConstantSheaf{S,F<:Functor} <: AbstractSheaf
  site::S,
  functor::F
  struct ConstantSheaf(site, F::Functor)
      
  end
end

struct Cosheaf{S<:AbstractSite, F<:Functor} <: AbstractSheaf
  site::S
  functor::F
  function Cosheaf(site::S, functor::F) where {S,F}
    category(site) == dom(functor) || throw(ExceptionFunctorSheafMismatch(site, functor))
    iscontravariant(functor) == false || throw(ExceptionFunctorCovariant(functor))
    new{S,F}(site, functor)
  end
end

# SECTION
#########

abstract type AbstractSection end
## TODO abstract section is not exported in jpf/sheaves

struct Section{X<:Sheaf,D,V} <: AbstractSection
  sheaf::X
  domain::D
  value::V
end
# XXX This is duplicated from jpf/sheaves, but defined over our site-based sheaves

# accessors
sheaf(s::Section) = s.sheaf
domain(s::Section) = s.domain
value(s::Section) = s.value
functor(s::Section) = functor(sheaf(s))

# display
Base.show(io::IO, s::Section) = print(io, "$(value(s))\n  ⇑  \n$(domain(s))")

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
