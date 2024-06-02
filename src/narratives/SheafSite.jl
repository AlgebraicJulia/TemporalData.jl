using Catlab
import Catlab: functor
import Catlab.CategoricalAlgebra.Categories: CatSize
import Catlab.Theories: dom, codom, id, ob, hom
import Catlab.CategoricalAlgebra: legs, apex, feet, colimit, limit

using MLStyle
using MLStyle.Modules.AST

import Base: ∈

# @functor F: C => D begin
function functor_impl(head, body, __module__) 
  # parse head
  (funct, dom, codom) = @match head begin
    Expr(:call, :(=>), Expr(:call, :(:), F, Expr(:call, :×, C, D)), E) => (F, (C, D), E)
    Expr(:call, :(=>), Expr(:call, :(:), F, C), D) => (F, C, D)
    _ => error("Malformed expression")
  end
  # TODO when can the functor be parameterized?
  
  # do terms exist?
  maybename(x) = isdefined(__module__, x) ? getfield(__module__, x) : x
  Dom = maybename.(dom)
  Codom = maybename(codom)
  Ob, Hom = ob(Dom), hom(Dom)

  # does functor exist?
  functor = maybename(funct)

  # substitute instances of Ob, Hom, Cov, and S in the block
  substitute = @λ begin
    s :: Symbol -> @match s begin
      :Ob => Ob
      :Hom => Hom
      :Cov => Expr(:curly, :Cover, site)
      :S => site
      :Set => SetOb(ob(Codom))
      a => a
    end
    e :: Expr -> @match e begin
      Expr(:call, :Cover, args...) => Expr(:call, :Cover, Expr(:call, site), args...)
      e => Expr(e.head, substitute.(e.args)...)
    end
    e :: LineNumberNode -> nothing
    a -> a
  end
  defs = substitute(body)
  # TODO might need an @idiom macro

  # construct result block
  result = quote end
  if functor isa Symbol
    push!(result.args, quote
      struct $functor <: Functor{category...} end
      dom(::$(functor)) = category
      codom(::$(functor)) = dategory
    end)
  end
  push!(result.args, quote $defs end)
  #
  return result
end

# Hom(_, C)
# A bifunctor is a functor with two domains.
abstract type Bifunctor{Dom1<:Cat,Dom2<:Cat,Codom<:Cat} <: Functor{Dom1,Codom} end

# TODO 
struct Hom{Dom,Set} <: Bifunctor{Dom,Dom,Set}
  Hom(::Dom, x) where Dom = Representable{Dom}(x)
  Hom(x, ::Dom) where Dom = Corepresentable{Dom}(x)
end

# The hom functor. We need to define a macro to define the set 
@functor Hom : op(C) × C => Set begin
  Hom(C, x) = Representable(C, x)
  Hom(x, C) = Corepresentable(C, x)
end
# when Codom = Set, it becomes a C-Set

# Representable
@instance ThPresheaf{Ob,Hom,El} begin
  dom(f::Hom) = Hom.dom
  codom(f::Hom) = Hom.codom
  id(x::Ob) = identity(x) # TODO check id
  function compose(f::Hom, g::Hom)
    Hom(dom(f), codom(g))
  end
  El(x::Ob) = Representable(::C, x)
  coact(f::Hom, x::El(b)) = restrict(f, x)
end

  # # functoriality = contravariant action
  # coact(f::Hom(A,B), x::El(B))::El(A) ⊣ [A::Ob, B::Ob]
  # # action equations
  # (coact(f, coact(g, x)) == coact((f ⋅ g), x)) ⊣
  #   [A::Ob, B::Ob, C::Ob, f::(A → B), g::(B → C), x::El(C)]
  # (coact(id(A), x) == x) ⊣ [A::Ob, x::El(A)]

# @sheaf X : A => Set begin
#   @functor X begin end
# end
function sheaf_impl(head, body, __module__)
  # parse head
  (sh, cat) = @matchast head quote
     $Sh <: $C => (Sh, C)
     _ => error("A!!!")
  end

  # does cat exist?
  !is_defined(__module__, cat) || error("$cat is not yet defined")
  (category, is_site) = (λ -> (λ, issite(λ)))(getfield(__module__, cat))

  # does sheaf exist?
  sheaf = is_defined(__module__, sh) ? getfield(__module__, sh) : sh

  # substitute instances of Ob, Hom, Cov, S
  substitute = @λ begin
    s :: Symbol -> @match s begin
      :Ob => Ob
      :Hom => Hom
      :Cov => Expr(:curly, :Cover, site)
      :S => site
      a => a
    end
    e :: Expr -> @match e begin
      Expr(:call, :Cover, args...) => Expr(:call, :Cover, Expr(:call, site), args...)
      e => Expr(e.head, substitute.(e.args)...)
    end
    e :: LineNumberNode -> nothing
    a -> a
  end
  defs = substitute(body)

  result = quote end
  if sheaf isa Symbol
    push!(result.args, quote
      struct $sh <: AbstractSheaf
        site::$category
        functor::FIdentity
      end
    end)
  end
  push!(result.args, quote $defs end)
  #
  return result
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
