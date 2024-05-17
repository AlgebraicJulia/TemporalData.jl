"""

1. We need to clean up code.
  1a. Intervals are parameterized by an underlying "time category."
  1b. Exception types completely adopted

2. Code should be normalized
  2a. cluster by feature to prevent long source files
  2b. test cases migrated

"""
module TimeCategory

export StrictIntervalCat, WeakIntervalCat, StrictIntervalEmbedding, WeakIntervalEmbedding, WeakIntervalHomset, embed, compose, dom, codom 

import Base: (≤), (≥), (⊆), (⊇)

using Catlab
import Catlab: functor
import Catlab.CategoricalAlgebra.Categories: CatSize
import Catlab.Theories: dom, codom, id, ob, hom
import Catlab.CategoricalAlgebra: legs, apex, colimit, limit

using Reexport
using MLStyle

include("Intervals.jl")

@reexport using .AlgebraicIntervals

abstract type IntervalEmbedding end

# TODO jpf needs to export this i think
abstract type SmallCatSize <: CatSize end

""" The category of intervals and their embeddings """
struct IntervalCat <: Category{Interval, IntervalEmbedding, SmallCatSize} end

struct ExceptionWeakIntervalEmbedding <: Exception
  dom::Interval
  codom::Interval
  λ::Number
end

Base.showerror(io::IO, e::ExceptionWeakIntervalEmbedding) =
print(io, "The domain ", e.dom, " translated by ", e.λ, " becomes ", translate(e.dom, e.λ), " which is not within the codomain ", e.codom)

"""
setting: temporal data
"""
struct WeakIntervalEmbedding <: IntervalEmbedding
  dom::Interval
  codom::Interval
  λ::Number
  function WeakIntervalEmbedding(dom::Interval, codom::Interval, λ::Number)
    τ(dom, λ) ⊆ codom ? new(dom, codom, λ) : throw(ExceptionWeakIntervalEmbedding(dom, codom, λ))
  end
  function WeakIntervalEmbedding(dom::Interval, codom::Interval)
    dom ⊆ codom ? new(dom, codom, 0) : throw(ExceptionWeakIntervalEmbedding(dom, codom, 0))
  end
end

""" The category of intervals and their "weak" embeddings (a ↪ b if length(b) ≥ length(a)) """
struct WeakIntervalCat{T} <: Category{Interval, WeakIntervalEmbedding, SmallCatSize} where {T<:Number} end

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

struct ExceptionStrictIntervalEmbedding <: Exception
  dom::Interval
  codom::Interval
end

Base.showerror(io::IO, e::ExceptionStrictIntervalEmbedding) = print(io, "The domain ", e.dom, " is not within the codomain ", e.codom)

struct StrictIntervalEmbedding{T <: Number} <: IntervalEmbedding
  dom::Interval{T}
  codom::Interval{T}
  # nontrivial case
  function StrictIntervalEmbedding(dom::Interval{T}, codom::Interval{T}) where {T <: Number}
    dom ⊆ codom ? new{T}(dom, codom) : throw(ExceptionStrictIntervalEmbedding(dom, codom))
  end
# trivial case: returns the identity morphism
  function StrictIntervalEmbedding(dom::Interval{T}) where {T<:Number}
    new{T}(dom,dom)
  end
  # handy
  function StrictIntervalEmbedding(pair::ObjectPair{Interval{T}}) where {T<:Number}
    new{T}(pair.objects.data...)
  end
end

const SIE = StrictIntervalEmbedding

Base.show(io::IO, f::StrictIntervalEmbedding{T}) where T = print(io, "$(f.dom) ↪ $(f.codom)")
Base.show(io::IO, A::Type{StrictIntervalEmbedding{T}}) where T = print(io, "$(nameof(A)) over $T")

""" The category of intervals and their strict embeddings (inclusions). """
struct StrictIntervalCat{T} <: Category{Interval, StrictIntervalEmbedding, SmallCatSize} where T end

""" The content of the category of strict embeddings
"""
@instance ThCategory{Interval, StrictIntervalEmbedding} begin
  dom(f::StrictIntervalEmbedding) = f.dom
  codom(f::StrictIntervalEmbedding) = f.codom
  id(i::Interval) = StrictIntervalEmbedding(i)
  function compose(f::StrictIntervalEmbedding, g::StrictIntervalEmbedding)
    StrictIntervalEmbedding(dom(f), codom(g))
  end
end

""" This helper function captures both types and their instantiations."""
_union(T::DataType)::Union = Union{T, Type{T}}

ob(::_union(StrictIntervalCat{T})) where T = Interval{T}
homs(::_union(StrictIntervalCat{T})) where T = StrictIntervalEmbedding{T}

limit(d::ObjectPair{Interval{T}}) where T = ∩(d.objects...)
# limit(xs::Vararg{Interval{T}, N}) where {T<:Number,N} = foldl((∩), xs)
limit(f::SIE, g::SIE) = limit(Cospan(f, g))

""" Limit of a cospan of intervals """
limit(d::Multicospan{Interval{T}}) where T = ∩(getfield.(d.legs.data, :dom)...)

""" Colimit of two intervals is their union """
colimit(d::ObjectPair{Interval{T}}) where T = ∪(d.objects...)
colimit(i::Interval{T}, j::Interval{T}) where T = colimit(ObjectPair{Interval{T}}(i,j))

""" Since multispans are collections of arrows with the same domain, and arrows on StrictInt are inclusions, their coproduct is not disjoint and therefore is a simple union.
"""
colimit(d::Multispan{Interval{T}, StrictIntervalEmbedding{T}}) where T = ∪(getfield.(d.legs.data, :codom)...)
colimit(fs::AbstractVector{StrictIntervalEmbedding{T}}) where T = colimit(Multispan(fs))

function (⊆)(V::Vector{SIE{T}}, U::Vector{SIE{T}}) where T
	apex(Multicospan(V)) ⊆ apex(Multicospan(U)) || error("AAA!!!")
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


# Covers which refine each other are coverages. 



# ## COVERAGES, K: C -> Set

# A coverage is a collection of coverings which satisfy the refinement axiom. They allow categories without pullbacks to enjoy the benefits of a Grothendieck topology. While we supply an algorithm for determining how any given collection may fail refinement, in practice we trust the user to supply a valid coverage. 

# XXX nlab: More generally, given a coverage one can form hypercovers in the category of simplicial presheaves, by starting with a Cech nerve and then iteratively refining it in each degree further and further by more covers.

end
