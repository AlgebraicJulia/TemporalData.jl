module IntervalCategory

export StrictIntervalCat, WeakIntervalCat, StrictIntervalEmbedding, SIE, WeakIntervalEmbedding, WeakIntervalHomset, embed, compose, dom, codom, ob, hom, apex, legs, limit, colimit, (→), trivial_cut, category 

import Base: (≤), (≥), (⊆), (⊇), ∈

using Catlab
import Catlab: functor
import Catlab.CategoricalAlgebra.Categories: CatSize
import Catlab.Theories: dom, codom, id, ob, hom
import Catlab.CategoricalAlgebra: legs, apex, colimit, limit

using Reexport

include("IntervalObjects.jl")

@reexport using .IntervalObjects

abstract type IntervalEmbedding end

# TODO jpf needs to export this i think
abstract type SmallCatSize <: CatSize end

""" The category of intervals and their embeddings """
abstract type IntervalCat <: Category{Interval, IntervalEmbedding, SmallCatSize} end

## WEAK INTERVAL EMBEDDINGS
## ########################

struct ExceptionWeakIntervalEmbedding <: Exception
  dom::Interval
  codom::Interval
  λ::Number
end

Base.showerror(io::IO, e::ExceptionWeakIntervalEmbedding) =
print(io, "The domain ", e.dom, " translated by ", e.λ, " becomes ", translate(e.dom, e.λ), " which is not within the codomain ", e.codom)

"""    WeakIntervalEmbedding(dom::Interval, codom::Interval, λ::Number)

A weak interval embedding may be constructed if the domain may be translated into the codomain.
"""
struct WeakIntervalEmbedding <: IntervalEmbedding
  dom::Interval
  codom::Interval
  λ::Number
  function WeakIntervalEmbedding(dom::Interval, codom::Interval, λ::Number)
    τ(dom, λ) ⊆ codom ? new(dom, codom, λ) : throw(ExceptionWeakIntervalEmbedding(dom, codom, λ))
  end
  # TODO this is actually wrong. we should also check *if* an interval can be translated into another.
  function WeakIntervalEmbedding(dom::Interval, codom::Interval)
    dom ⊆ codom ? new(dom, codom, 0) : throw(ExceptionWeakIntervalEmbedding(dom, codom, 0))
  end
end
export WeakIntervalEmbedding

""" The category of intervals and their "weak" embeddings (a ↪ b if length(b) ≥ length(a)) """
abstract type WeakIntervalCat{T} <: Category{Interval, WeakIntervalEmbedding, SmallCatSize} where {T<:Number} end
export WeakIntervalCat

"""
Distinguished from the category of intervals and their strict embeddings, we implement the category of Intervals (which we call "loose interval embeddings") as defined by Schultz, Spivak, and Vasilakopoulou in "Dynamical systems and sheaves."
"""
@instance ThCategory{Interval, WeakIntervalEmbedding} begin
  dom(f::WeakIntervalEmbedding) = f.dom
  codom(f::WeakIntervalEmbedding) = f.codom
  id(i::Interval) = WeakIntervalEmbedding(i, i, 0)
  function compose(f::WeakIntervalEmbedding, g::WeakIntervalEmbedding)
    WeakIntervalEmbedding(dom(f), codom(g), f.λ + g.λ)
  end
end

# accessors
ob(::WeakIntervalCat{T}) where T = Interval{T}
hom(::WeakIntervalCat{T}) where T = WeakIntervalEmbedding{T}

# since the hom-set between two intervals is itself an interval, it is also internal
struct WeakIntervalHomset
  dom::Interval
  codom::Interval
  homset::Interval
  function WeakIntervalHomset(dom::Interval, codom::Interval)
    new(dom, codom, WeakIntervalEmbedding(∂(codom-dom)...))
  end
end

## STRICT INTERVAL EMBEDDINGS
## ##########################

struct ExceptionStrictIntervalEmbedding <: Exception
  dom::Interval
  codom::Interval
end

Base.showerror(io::IO, e::ExceptionStrictIntervalEmbedding) = print(io, "The domain ", e.dom, " is not within the codomain ", e.codom)

struct StrictIntervalEmbedding{T<:Number} <: IntervalEmbedding
    dom::Interval{T}
    codom::Interval{T} 
    # nontrivial case
    function StrictIntervalEmbedding(dom::Interval{T}, codom::Interval{T}) where {T <: Number}
        dom ⊆ codom ? new{T}(dom, codom) : throw(ExceptionStrictIntervalEmbedding(dom, codom))
    end
    # this method is for hom, which returns StrictIntervalEmbedding{T}
    function StrictIntervalEmbedding{T}(dom::Interval{T}, codom::Interval{T}) where {T<:Number}
        new(dom, codom)
    end
    # trivial case: returns the identity morphism
    function StrictIntervalEmbedding(dom::Interval{T}) where {T<:Number}
        new{T}(dom,dom)
    end
    # convenience
    function StrictIntervalEmbedding(dom::T, codom::T) where {S,T<:Union{S,Interval{S}}}
        dom = dom isa Interval ? dom : Interval(dom)
        codom = codom isa Interval ? codom : Interval(codom)
        new{T}(dom,codom)
    end
    # handy
    function StrictIntervalEmbedding(pair::ObjectPair{Interval{T}}) where {T<:Number}
        new{T}(pair.objects.data...)
    end
end

""" alias for StrictIntervalEmbedding """
const SIE = StrictIntervalEmbedding

# display method
Base.show(io::IO, f::StrictIntervalEmbedding{T}) where T = print(io, "$(dom(f)) ↪ $(codom(f))")

# TODO this is dubious
function Base.isless(x::StrictIntervalEmbedding{T}, y::StrictIntervalEmbedding{T}) where T
    length(codom(x)) ≤ length(codom(y))
end

""" checks if there is an inclusion between two intervals """
(→)(i::Interval{T}, j::Interval{T}) where T = i ⊆ j

function Base.isless(x::StrictIntervalEmbedding{T}, y::StrictIntervalEmbedding{T}) where T
    length(codom(x)) ≤ length(codom(y))
end


""" The category of intervals and their strict embeddings (inclusions). """
abstract type StrictIntervalCat{T} <: Category{Interval, StrictIntervalEmbedding, SmallCatSize} where T end

""" The instantiation of the category of strict embeddings """
@instance ThCategory{Interval, StrictIntervalEmbedding} begin
  dom(f::StrictIntervalEmbedding) = f.dom
  codom(f::StrictIntervalEmbedding) = f.codom
  id(i::Interval) = StrictIntervalEmbedding(i)
  function compose(f::StrictIntervalEmbedding, g::StrictIntervalEmbedding)
    StrictIntervalEmbedding(dom(f), codom(g))
  end
end
# TODO PR to Catlab to make instantiation create the abstract type

# accessors
ob(::StrictIntervalCat{T}) where T = Interval{T}
ob(::Type{StrictIntervalCat{T}}) where T = Interval{T}

hom(::StrictIntervalCat{T}) where T = StrictIntervalEmbedding{T}
hom(::Type{StrictIntervalCat{T}}) where T = StrictIntervalEmbedding{T}

hom(::Type{C}, x, y) where C = hom(C)(x,y)

export hom

# generally useful, upstream? TODO
Base.in(x, ::C) where {O,H,S,C<:Category{O,H,S}} = x isa ob(C) || x isa hom(C)
Base.in(x, ::Type{C}) where {O,H,S,C<:Category{O,H,S}} = x isa ob(C) || x isa hom(C)

# more display methods
function Base.show(io::IO, cospan::Multicospan{Interval{T}, SIE{T}, K}) where {T,K}
    head = apex(cospan)
    left, right = feet(cospan)
    print(io, "Cospan:\n    $head   \n   ╱      ╲\n$left  $right")
end

function Base.show(io::IO, span::Multispan{Interval{T}, SIE{T}, K}) where {T,K}
    head = apex(span)
    left, right = feet(span)
    print(io, "Span:\n    $head   \n   ╱      ╲\n$left  $right")
end


# TODO
# function Base.show(io::IO, cospans::Vector{Multicospan{Interval{T}, SIE{T}, K}}) where {T,K} end


"""   cut(i::Interval{T}, p::T)::Vector{Interval} where {T<:Number}

If p ∈ i, then we return the two intervals which cover it
"""
cut(i::Interval{T}, p::T) where T = p ∈ i ? ObjectPair(Interval(bot(i), p), Interval(p, top(i))) : error("Need exception type")

trivial_cut(i::Interval{T}) where T = cut(i, bot(i))

# categorical algebra

""" Limit of two intervals is their meet, which is their intersection """
limit(d::ObjectPair{Interval{T}}) where T = ∩(d.objects...)

""" Limit of two SIE is the limit of their cospan """
limit(f::SIE, g::SIE) = limit(Cospan(f, g))

""" Limit of a cospan of intervals """
limit(d::Multicospan{Interval{T}}) where T = ∩(getfield.(d.legs.data, :dom)...)

""" Colimit of a pair of two intervals is their union """
colimit(d::ObjectPair{Interval{T}}) where T = ∪(d.objects...)

""" Colimit of two intervals is their union. Convenience function pre-composing ObjectPair """
colimit(i::Interval{T}, j::Interval{T}) where T = colimit(ObjectPair{Interval{T}}(i,j))

""" Since multispans are collections of arrows with the same domain, and arrows on StrictInt are inclusions, their coproduct is not disjoint and therefore is a simple union.
"""
colimit(d::Multispan{Interval{T}, StrictIntervalEmbedding{T}}) where T = ∪(getfield.(d.legs.data, :codom)...)
colimit(fs::AbstractVector{StrictIntervalEmbedding{T}}) where T = colimit(Multispan(fs))

"""   cut(i::Interval{T}, p::T)::Vector{Interval} where {T<:Number} :: ObjectPair(Interval, Interval)

If p ∈ i, then we return the two intervals which cover it
"""
cut(i::Interval{T}, p::T) where T = p ∈ i ? ObjectPair(Interval(bot(i), p), Interval(p, top(i))) : error("Need exception type")

trivial_cut(i::Interval{T}) where T = cut(i, bot(i))

""" 
Given two vectors of Strict Interval Embeddings, check that the first is contained in the second. Since StrictIntervalCat is posetal, we just need to check this relation on the apex 
"""
function (⊆)(V::Vector{SIE{T}}, U::Vector{SIE{T}}) where T
	apex(Multicospan(V)) ⊆ apex(Multicospan(U)) || error("The apex of $V is not included in the apex of $U")
end

(⊇)(U::Vector{SIE{T}}, V::Vector{SIE{T}}) where {T<:Number} = V ⊆ U

""" The category of strict embeddings is a subcategory of weak embeddings """
struct FWeakenInterval <: Functor{StrictIntervalCat, WeakIntervalCat} end
dom(::FWeakenInterval) = StrictIntervalCat
codom(::FWeakenInterval) = WeakIntervalCat
do_ob_map(::FWeakenInterval, i::Interval) = i
do_hom_map(::FWeakenInterval, f::StrictIntervalEmbedding{T}) where T = WeakIntervalCat(dom(f), codom(f), 0)

# TODO this will be dispatched over discrete or continuous

""" discover(i::Interval{Int})
This returns all possible Johnstone coverages (i.e., 2-partitions) of an interval.
"""
discover(i::Interval{Int}) = cut.(Ref(i), bot(i):(top(i)-1))

# TODO this needs to be a continuous range
discover(i::Interval{Float64}) = cut.(Ref(i), bot(i):(top(i)-1))

# TODO is there an alias for multicospan which is parameterized by the category?
# is_covering(d::Multicospan{Interval{T}, StrictIntervalEmbedding{T}}) = 

""" Two intervals are bordering if they only share one boundary
This may also be achieved by checking if their limit is a trivial embedding of the underlying number category
```
isdiagonal(limit(ObjectPair(i,j)))
```
"""
is_bordering(i::Interval, j::Interval) = top(i) == bot(j)

function is_bordering(intervals::Vector{Interval{T}}) where {T<:Number} end

# apply to legs of multicospan
function is_bordering(coverfam::Multicospan{Interval, StrictIntervalEmbedding})
  any(Base.Iterators.partition(coverfam.data, 2, 1)) do i
    bordering(i...)
  end
end

end
