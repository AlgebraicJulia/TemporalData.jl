# module IntervalSite

export AbstractSite, Site, Cover, covers, category, ob, homs, DiscreteTime, ContinuousTime, JohnstoneCoverage, JohnstoneCover, AbstractCover, PartitionCover, site, refine, apex, cuts, limit, (→)

using Catlab
import Catlab: functor
import Catlab.CategoricalAlgebra.Categories: CatSize
import Catlab.Theories: dom, codom, id, ob, hom
import Catlab.CategoricalAlgebra: legs, apex, feet, colimit, limit

using MLStyle
using Reexport
import Base: (≤)

include("IntervalObjects.jl")
include("IntervalCategory.jl")

abstract type AbstractSite end

"""
Mathematically, a site is a category equipped with a coverage. In practice, since we already working in a category, defining a site is essentially the act of defining a coverage.

In order to implement a site, you need to...

	1. define `struct MySite{C} <: Site{C} end`
  2. define `struct MyCover{S} <: AbstractCover{S} end`
  3. implement `covers` for this struct. This validates the covering.
	4. implement `refine` and `isrefinement` for this struct. This defines how refinement works on this site.

"""
abstract type Site{C<:Category} <: AbstractSite end
# TODO move to jpf/sheaves

# accessors
category(::Union{S, Type{S}}) where {C, S<:Site{C}} = C
ob(::Union{S, Type{S}}) where {C, S<:Site{C}} = ob(C)
homs(::Union{S, Type{S}}) where {C, S<:Site{C}} = hom(C)

# show method
Base.show(io::IO, site::S) where {C<:Category, S<:Site{C}} = print(io, "Site($(category(site)), $(nameof(typeof(site))))") 

# error handling
struct ExceptionObjectCategoryTypeMismatch <: Exception
  T::DataType
  C::DataType
end

Base.showerror(io::IO, e::ExceptionObjectCategoryTypeMismatch) = print(io, "type $T disagrees with object type for $C")

# ## COVERS

""" Abstract Covers are parameterized by their site """
abstract type AbstractCover{S<:AbstractSite} end

# accessors
site(U::AbstractCover{S}) where S = S
category(U::AbstractCover{S}) where S = category(S)

""" Every cover is a cospan satisfying a "covering" condition defined by the coverage (i.e., the site) """
struct Cover{S} <: AbstractCover{S}
  cospan::Multicospan
  #
  function Cover(::S, cospan::Multicospan) where {C, S<:Site{C}}
    apex(cospan) isa ob(S) || error("$apex is not an object of the site $S")
    feet(cospan) isa AbstractVector{ob(S)} || error("$(typeof(feet)) are not object of the site $C")
    #
    new{S}(cospan)
  end
  function Cover(::S, objects::AbstractVector) where S
    new{S}(Cospan(objects...))
  end
end
# TODO what is a trivial cover in a site?

# accessors
apex(U::Cover{S}) where S = apex(U.cospan)
legs(U::Cover{S}) where S = legs(U.cospan)
feet(U::Cover{S}) where S = dom.(legs(U))

# diagram methods
limit(U::Cover{S}) where S = limit(legs(U))

# display
Base.show(io::IO, cover::Cover{S}) where S = print(io, "$(apex(cover)) $(legs(cover))")

""" Implement this to check if a covering in a site is valid """
function covers(U::AbstractCover{S}) where S end

""" in a given site, applies its morphism to any two given covers """
path(V::Cover{S}, U::Cover{S}) where {C,S<:Site{C}} = homs(S)(apex(V), apex(U))

"""
"If {fᵢ:cᵢ→ c}ᵢ is a covering family and g:b→c, then there exists a covering family {hⱼ:bⱼ→b}ⱼ such that each composite g∘hⱼ factors through some fᵢ"

Sheaf Theory through Examples, Rosiak (p. 316)

Implement this method in order to produce refinements of covers in your site.
"""
refine(U::AbstractCover{S}, V::AbstractCover{S}) where S = U

""" Implement this to check if one cover refines the other """
function isrefinementof(V::AbstractCover{S}, U::AbstractCover{S}) where S end

(≤)(V::AbstractCover{S}, U::AbstractCover{S}) where S = isrefinementof(V, U)

# JOHNSTONE COVERAGE
####################

""" Johnstone Coverage """
struct JohnstoneCoverage{C} <: Site{C} end

# define the site. In this case, we define two.
const DiscreteTime = JohnstoneCoverage{StrictIntervalCat{Int64}}
const ContinuousTime = JohnstoneCoverage{StrictIntervalCat{Float64}}

# display method
Base.show(io::IO, U::Cover{S}) where {C,S<:JohnstoneCoverage{C}} = print(io, "JohnstoneCover($(C()), $(apex(U)), $(legs(U)))")

covers(U::Cover{S}) where {C, S<:JohnstoneCoverage{C}} = apex(U) ⊆ coproduct(feet(U))

"""   cut(i::Interval{T}, p::T)::Vector{Interval} where {T<:Number}

If p ∈ i, then we return the two intervals which cover it
"""
cut(i::Interval{T}, p::T) where T = p ∈ i ? ObjectPair(Interval(bot(i), p), Interval(p, top(i))) : error("Need exception type")

trivial_cut(i::Interval{T}) where T = cut(i, bot(i))

# REFINEMENT
############

""" does the apex of a cover admit a map into the apex of the other """
(→)(V::Cover{S}, U::Cover{S}) where {C,S<:Site{C}} = apex(V) ⊆ apex(U)

""" checks that every foot of V is included into a foot of U """
function isrefinementof(V::Cover{S}, U::Cover{S}) where {C,S<:JohnstoneCoverage{C}}
  (V → U) && any(v -> any(u -> v ⊆ u, feet(U)), feet(V)) 
end

"""   refine(U::Cover{S}, f::Hom) where {H,C,S<:JohnstoneCoverage{C}} 

Refines a Cover over U along a morphism g: V → U by a component-wise pullback of U. Returns a new Cover over V.
"""
function refine(U::Cover{S}, g::Hom) where {Hom,C,S<:JohnstoneCoverage{C}}
  # f isa homs(S) || throw(ExceptionHomNotInSite{Hom, S}(f, S))
  codom(g) == apex(U) || throw(ExceptionCodomApex{Hom, S}(S, g, U))
 
  # TODO this breaks generality by assuming discrete time, SIE morphism
  out = SIE.(convert(Vector{Interval{Int}}, filter(!isnothing, pullback.(legs(U), Ref(g)))), Ref(dom(g)))
  @match out begin
    [x] && if length(out) == 1 end => Cover(S(), SIE.(trivial_cut(dom(x)), Ref(dom(g))))
    _ => Cover(S(), out)
  end
end

""" refine(U::Cover{S}, V::Cover{S}) where {C,S<:JohnstoneCoverage{C}}

Example:
 - covering family: f₁: [1,3] --> [1,7] <-- [3,6] :f₂\n
 - arbitrary map with same codomain g: [5,7] -> [1,7]\n
 - covering family h₁: [5,6] --> [5,7] <-- [6,7] :h₂

"""
function refine(U::Cover{S}, V::Cover{S}) where {C, S<:JohnstoneCoverage{C}}
  V ≤ U || error("$V is not a refinement of $U")
  out = map(legs(U)) do f
    SIE(pullback(f, g), codom(f))
  end
  Cover(S(), Cospan(out...))
end
# TODO need to 
#   1) fill in missing opens
#   2) fix error in homs. pertaining to generic versus parametric def of cat

""" 
The opens of a JohnstoneCover are two partitions given by a single "cut," or some number within the apex. Because refinement of JohnstoneCovers along one of its opens is equivalent to subdividing the open, we store an arbitrary number of opens. Furthermore, since we do not care about the "shape" of the cover, we store this list of opens flatly ignoring the tree structure.
"""
struct PartitionCover{S,T,E} <: AbstractCover{S}
  apex::T
  cuts::Vector{E}
  #
  function PartitionCover(::S, apex::T, cuts::Vector{E}) where {E,T,C,S<:Site{C}}
    apex isa ob(S) || error("$apex is not an object of the site $S")
    E <: Union{ob(S).parameters...} || error("$E is not a parameter of $C")
    cuts ⊆ apex || error("$cuts are not contained within $apex")
    # TODO do we ignore cuts in the apex?
    new{S,T,E}(apex, sort(unique(cuts)))
  end
end

# accessors
apex(U::PartitionCover{S,T,E}) where {E,T,C,S<:Site{C}} = U.apex
cuts(U::PartitionCover{S,T,E}) where {E,T,C,S<:Site{C}} = U.cuts

# for redundancy
feet(U::PartitionCover{S,T,E}) where {E,T,C,S<:Site{C}} = U.cuts

# display methods
Base.show(io::IO, U::PartitionCover{S,T,E}) where {E,T,C,S<:Site{C}} = U

# methods
covers(U::PartitionCover{S,T,E}) where {E,T,C,S<:Site{C}} = minimum(cuts(U)) ≤ bot(apex(U)) && maximum(cuts(U)) ≥ top(apex(U))

(→)(V::PartitionCover{S,T,E}, U::PartitionCover{S,T,E}) where {E,T,C,S<:Site{C}} = apex(V) ⊆ apex(U)
function isrefinementof(V::A, U::A) where {E,T,C,S<:Site{C},A<:PartitionCover{S,T,E}}
  (V → U) && (cuts(U) == cuts(V)) || !any(cut -> bot(apex(V)) < cut < top(apex(V)), cuts(U))
end

## ALGORITHMS

# function check_refinement_axiom(coverings::Vector{Cover{S}}) where S
#   cfs = coveringfamilies
#   cond(k::Interval) = cfs[top(k)] ≤ cfs[bot(k)]
#   # # XXX unhappy with while loop
#   n = length(cfs)
#   out=let idx=1, count=0, J=jsl(n), refines=[]
#     while count ≤ n && idx ≤ n 
#       if cond(J[idx])
#         push!(refines, (J[idx], true))
#         count += 1
#       else
#         push!(refines, (J[idx], false))
#       end
#       idx += 1
#     end
#   refines
#   end
#   return out
# end

# function is_covered(U::Cover{S}, object) where {C,S<:Site{C}}
#   apex(U) == object
# end

# JohnstoneCover(cospan::Multicospan) = Cover(JohnstoneDiscSite(), cospan)
# JohnstoneCover(apex::T, opens::Vector{T}) where T = Cover(JohnstoneDiscSite(), apex, opens)
# JohnstoneCover(apex::T, cuts::Vector{E}) where {T, E} = PartitionCover(JohnstoneDiscSite(), apex, cuts)

# bar(a::T) where {T<:Union{ob(JohnstoneSite).parameters...}} = 1

# exceptions
struct ExceptionJohnstoneCover <: Exception end
Base.showerror(io::IO, e::ExceptionJohnstoneCover) = print(io, "Covering family does not agree on codomain.")

struct ExceptionHomNotInSite{Hom, S<:AbstractSite} <: Exception 
  g::Hom
  site::S
end
Base.showerror(io::IO, e::ExceptionHomNotInSite) = print(io, "$g is not a morphism in $S")

struct ExceptionCodomApex{Hom, S<:AbstractSite} <: Exception 
  g::Hom
  U::Cover{S}
end
Base.showerror(io::IO, e::ExceptionCodomApex) = print(io, "Codomain of $g does not agree with apex of $U")

# end
