using TemporalData
using Catlab
import Catlab.CategoricalAlgebra.Categories: CatSize

abstract type SmallCatSize <: CatSize end

using MLStyle
using MLStyle.Modules.Cond

# TODO should we implement a constructor for our category?

# let's a generic representable struct 
struct Representable{C,T}
  x::T
  function Representable(::Type{C}, x::Union{Ob, Hom}) where {C,Ob,Hom}
    @cond begin
      x isa ob(C) => new{C,ob(C)}(x)
      x isa hom(C) => new{C,hom(C)}(x)
      _ => error("AA!!")
    end
  end
end
# TODO id like to just store obs and homs here
# struct Representable{C,T}
#   x::T
#   Representable(::Type{C}, x::Ob) = new{C,ob(C)}(x)
#   Representable(::Type{C}, x::Hom) = new{C,hom(C)}(x)
# end

Repr{C,T} = Representable{C,T}

# let's define a way to check if we can restrict
(↓)(a::R,b::R) where {Ob,C<:StrictIntervalCat{Int},R<:Repr{C,Ob}} = b.x ⊆ a.x
# TODO is there a Hom(b.x, a.x)

# a restriction map is a morphism in representables
struct Restriction{R}
  U::R
  V::R
  function Restriction(U::R, V::R) where R
    U ↓ V ? new{R}(U, V) : error("AAA!!")
  end
  function Restriction(::Type{C}, f::Hom) where {C,Hom}
    new{Representable{C,ob(C)}}(Representable(C,codom(f)),Representable(C,dom(f))) 
  end
end

# with Representable and Restriction, we can define a category
@instance ThCategory{Repr{C,Ob},Repr{C,Hom},SmallCatSize} begin
  dom(f::Hom) = f.dom
  codom(f::Hom) = f.codom
  id(x::Ob) = x
  function compose(f::Hom, g::Hom)
    Hom(dom(f), codom(g))
  end
end

# and a functor...
struct FRepr{C} <: Functor{C, Repr{C}}
dom(::FRepr{C}) = C
codom(::FRepr{C}) = Repr{C}

# ...and therefore a sheaf!
@sheaf ShRepresentable <: C
  site::C
  functor
end
# macro will define our accessors

# let's implement restriction
function restrict(x::Representable{C,T}, y::Representable{C,T}) where {C,T}
  
end



