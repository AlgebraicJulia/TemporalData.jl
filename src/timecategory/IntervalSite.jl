module IntervalSite

using Catlab
import Catlab: functor
import Catlab.CategoricalAlgebra.Categories: CatSize
import Catlab.Theories: dom, codom, id, ob, hom
import Catlab.CategoricalAlgebra: legs, apex, colimit, limit

using MLStyle
using Reexport

@reexport using .TimeCategory

abstract type AbstractSite end

# TODO move to jpf/shaves
"""
Mathematically, a site is a category equipped with a coverage. In practice, since we already working in a category, defining a site is essentially the act of defining a coverage.
"""
abstract type Site{C<:Category} <: AbstractSite end

_union(T::TypeVar)::Union = Union{T, Type{T}}

# accessors
category(::_union(S)) where {C, S<:Site{C}} = C

ob(::_union(S)) where {C, S<:Site{C}} = ob(C)
homs(::_union(S)) where {C, S<:Site{C}} = hom(C)

# show method
Base.show(io::IO, site::S) where {C<:Category, S<:Site{C}} = print(io, "Site($(category(site)), $(nameof(typeof(site))))") 

struct ExceptionObjectCategoryTypeMismatch <: Exception
  T::DataType
  C::DataType
end
Base.showerror(io::IO, e::ExceptionObjectCategoryTypeMismatch) = print(io, "type $T disagrees with object type for $C")

# instantiating structures
""" Johnstone Coverage

The Johnstone coverage is a collection of Johnstone covers for some object U which satisfy the refinement axiom. "The Johnstone coverage on Tw(C) is defined as follows: a covering family for an object (h:x→z)∈Tw(C) is any pair of maps (1x,g):f→h and (f,1z):g→h in Tw(C) where g∘f=h in C,

  x <--1x-- x     y <---f-- x
  |         |     |         |
  f         h     g         h
  |         |     |         |
  v         v     v         v
  y --g---> z     z --1z--> z
"""
struct JohnstoneCoverage{C} <: Site{C} end

# helpful
JohnstoneSite = JohnstoneCoverage{StrictIntervalCat{Int64}}

# cover
abstract type AbstractCover{S<:Site} end

# accessors
site(U::AbstractCover{S}) where S = S
category(U::AbstractCover{S}) where S = category(S)

# methods
refine(V::AbstractCover{S}, U::AbstractCover{S}) where S = U

# ## Covers
struct JohnstoneCover{E, T, C} <: AbstractCover{JohnstoneCoverage{C}}
  apex::T
  cuts::Vector{E}
end

""" The user has provided the apex of the cover """
function cover(::Union{S, Type{S}}, apex::T, feet::Vector{E}) where {E,T,C,S<:JohnstoneCoverage{C}}
  apex isa ob(S) || throw(ExceptionObjectCategoryTypeMismatch(T, S))
  E ∈ T.parameters || error("AA!") 
  JohnstoneCover{E, T, C}(apex, [Interval(1)])
end

""" The user has provided a cospan which they assert is a proper cover """
function cover(::Union{S, Type{S}}, d::Cospan{T}) where {T, C, S<:JohnstoneCoverage{C}}
  T isa ob(S) || throw(ExceptionObjectCategoryTypeMismatch(T, S))
  Johnstone{T, S}(apex(d))
end

# accessors
apex(U::AbstractCover{S}) where S = U.apex
cuts(U::JohnstoneCover{S}) where S = U.cuts

# show methods
# TODO implement more
function Base.show(io::IO, U::JohnstoneCover{T, C}) where {T, C<:Category}
  cuts = cuts(S);
  @match length(cuts) begin
    2 => "$(cuts[1]) ↪ $(apex(U)) ↩ $(cuts[2])"
    _ => U
  end
end

# exceptions
struct ExceptionJohnstoneCover <: Exception end
Base.showerror(io::IO, e::ExceptionJohnstoneCover) = print(io, "Covering family does not agree on codomain.")

# diagram methods 
""" Johnstone Covers are cospans """
to_cospan(U::JohnstoneCover{S}) where S = U

limit(U::JohnstoneCover{S}) where S = limit(to_cospan(U))

# methods

""" cut(i::Interval{T}, p::T)::Vector{Interval} where {T<:Number}

If p ∈ i, then we return the two intervals which cover it
"""
function cut(i::Interval{T}, p::T) where {T<:Number}
  p ∈ i ? ObjectPair(Interval(bot(i), p), Interval(p, top(i))) : error("Need exception type")
end

""" pcover(i::Interval)::[Cospan, Cospan]
There are at most two trivial JohnstoneCovers for any given interval: the cut at the first boundary and the cut at the second boundary.
"""
function pcover(i::Interval)
  _id = id(StrictIntervalCat(), i)
  [Cospan(_id, SIE(Interval(bot(i)), i)), Cospan(_id, SIE(Interval(top(i)), i))]
end

# does the apex of a cover admit a map into the apex of the other
(→)(V::JohnstoneCover{S}, U::JohnstoneCover{S}) where S = apex(V) → apex(U)
path(V::JohnstoneCover{S}, U::JohnstoneCover{S}) where S = homs(S)(apex(V), apex(U))

# ## Refinement

""" Refinement

"If {fᵢ:cᵢ→ c}ᵢ is a covering family and g:b→c, then there exists a covering family {hⱼ:bⱼ→b}ⱼ such that each composite g∘hⱼ factors through some fᵢ"

Sheaf Theory through Examples, Rosiak (p. 316)

Example:

covering family: f₁: [1,3] --> [1,7], f₂:[3,6] --> [1, 7]
arbitrary map with same codomain g: [5,7] -> [1,7]
covering family h₁: [5,6] --> [5,7], h₂:[6,7] --> [5,7]
"""
function refine() end

""" 
Refine a JohnstoneCover over U along a morphism g: V → U by a component-wise pullback of U.
"""
function refine(U::JohnstoneCover{S}, g::R) where {T, S, R}
  g isa homs(S) || error("AAA!")
  codom(g) == apex(U) || error("BBB!!")
  map(legs(U)) do f
    pullback(f, g)
  end
end

function refine(U::JohnstoneCover{S}, V::JohnstoneCover{S}) where S
  (V → U) || throw(ExceptionRefinementPath(U, V))
  refine(U, V)
end

function isrefinementof(V::JohnstoneCover{S}, U::JohnstoneCover{S}) where S
  (V → U) && (cut(U) == cut(V) || any(u -> apex(V) ⊆ u, dom.(legs(U)))) 
end

(≤)(V::JohnstoneCover{S}, U::JohnstoneCover{S}) where S = isrefinementof(V, U)

function check_refinement_axiom(coverings::Vector{JohnstoneCover{S}}) where S
  cfs = coveringfamilies
  cond(k::Interval) = cfs[top(k)] ≤ cfs[bot(k)]
  # # XXX unhappy with while loop
  n = length(cfs)
  out=let idx=1, count=0, J=jsl(n), refines=[]
    while count ≤ n && idx ≤ n 
      if cond(J[idx])
        push!(refines, (J[idx], true))
        count += 1
      else
        push!(refines, (J[idx], false))
      end
      idx += 1
    end
  refines
  end
  return out
end

## TESTS
module IntervalSiteTest

## TEST
_1 = Interval(1)
_2 = Interval(2)
_12 = Interval(1,2)
_1t12 = SIE(_1, _12)
_2t12 = SIE(_2, _12)
c1 = Cospan(_1t12, _2t12)

_35 = Interval(3,5)
_58 = Interval(5,8)
_38 = Interval(3,8)
_35t38 = SIE(_35,_38)
_58t38 = SIE(_58,_38)
c2 = Cospan(_35t38, _58t38)

_3 = Interval(3)
_4 = Interval(4)
_34 = Interval(3,4)
_3t34 = SIE(_3, _34)
_4t34 = SIE(_3, _34)
c3 = Cospan(_3t34, _4t34)

jx = JohnstoneCover(SIE(Interval(1, 5), Interval(1, 20)), SIE(Interval(5, 20), Interval(1, 20)));
jy = JohnstoneCover(SIE(Interval(5, 17), Interval(5, 20)), SIE(Interval(17,20), Interval(5,20)));
jz = JohnstoneCover(SIE(Interval(1, 3), Interval(1, 10)), SIE(Interval(3, 10), Interval(1, 10)));
jz1 = JohnstoneCover(SIE(Interval(2, 3), Interval(2,9)), SIE(Interval(3, 9), Interval(2,9)));
jz2 = JohnstoneCover(SIE(Interval(2, 4), Interval(2,9)), SIE(Interval(4, 9), Interval(2,9)));

_110 = Interval(1, 10)
_00x = SIE(Interval(1, 3), _110)
_00y = SIE(Interval(3,10), _110)
_cxy = Cospan(_00x, _00y);
_jxy = cover(_cxy)

_029 = Interval(2, 9)
_00z = SIE(Interval(2, 4), _029)
_00w = SIE(Interval(4, 9), _029)
_czw = Cospan(_00z, _00w);
_jzw = cover(_czw)

apex(_czw) → apex(_cxy)

# should fail
_jzw ≤ _jxy


g = SIE(Interval(7, 20), Interval(1, 20))
ref1 = refine(JohnstoneCoverage{StrictIntervalCat{Int64}}(), jx, g)
ref2 = refine(JohnstoneCoverage{StrictIntervalCat{Int64}}(), jz, jz1)

end
## 


function is_covered(::JohnstoneIntervalSite{T}, U::JohnstoneCover, object)
  apex(U) == object
end



end
