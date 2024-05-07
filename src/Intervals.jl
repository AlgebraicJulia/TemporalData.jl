module Intervals

export Interval, IntervalEmbedding, StrictIntervalEmbedding, WeakIntervalEmbedding, WeakIntervalHomset, embed, compose, τ, isembedded, dom, codom, bot, top

# Base
import Base: min, max, (+), (-), (≤), (≥), (<), (>), (<<), (>>), (⊆), (⊇), (∈), length

# AlgebraicJulia dependencies
import Catlab: top, (∧), (∨), dom, codom
import Catlab.CategoricalAlgebra.Categories: CatSize
using Catlab

# Other dependencies
using MLStyle

struct ExceptionInterval <: Exception
  bot::Number
  top::Number
end

Base.showerror(io::IO, e::ExceptionInterval) = print(io, "Malformed interval: the first component must bounded from above by the second, but received ", e.bot, " and ", e.top)

"""
Closed intervals in ℝ or ℕ. 

Intervals are important constructions in many mathematical settings, but for simplicity today we implement them as ordered tuples.
"""
struct Interval
  bot::Number
  top::Number
  Interval(bot, top) = bot ≤ top ? new(bot, top) : throw(ExceptionInterval(bot, top))
end

# accessors
top(i::Interval) = i.top
bot(i::Interval) = i.bot 

# boundary of interval
∂(i::Interval) = (bot(i), top(i))

# geometry
Base.length(i::Interval) = abs(top(i) - bot(i))

# numbers embed into intervals
embed(x::Number) = Interval(x,x)
Interval(x) = Interval(x,x)

# for intervals on ℝ, equal endpoints is trivial embedding
isembedded(i::Interval) = bot(i) == top(i)

# commutative group
(+)(i::Interval, j::Interval) = Interval(bot(i) + bot(j), top(i) + top(j))
(-)(i::Interval, j::Interval) = Interval(bot(i) - bot(j), top(i) - top(j))

"""Interval → Number → Interval

Applies right-addition by a number λ to the components of the interval, i.e., translation.

"""
τ(i::Interval, λ::Number) = embed(λ) + i
τ(λ::Number, i::Interval) = i + embed(λ)

($)(fs::Tuple{Function, Function}, x::Interval) = map(f -> f(x), fs)

# subset inclusion
(∈)(x::Number, i::Interval) = x ≥ bot(i) && x ≤ top(i)

# intervals are ordered
(≤)(i::Interval, j::Interval) = bot(i) ≤ bot(j)
(≥)(i::Interval, j::Interval) = top(i) ≥ top(j)
(<)(i::Interval, j::Interval) = bot(i) < bot(j)
(>)(i::Interval, j::Interval) = top(i) > top(j)

(<<)(i::Interval, j::Interval) = top(i) < bot(j)
(>>)(i::Interval, j::Interval) = bot(i) > top(j)

# because Numbers are a lattice
(∧)(x::Number, y::Number) = minimum((x,y)) 
(∨)(x::Number, y::Number) = maximum((x,y))

# TODO wrong
(∩)(i::Interval, j::Interval) = @match (i, j) begin
  if i == j end => i
  if i << j end => nothing 
  if i < j end => Interval(bot(j), top(i))
  _ => nothing
end

(∪)(i::Interval, j::Interval) = @match (i, j) begin
  if i == j end => i # this is already captured but we explicitly state it
  if i ≤ j && bot(j) ≤ top(i) end => Interval(bot(i) ∧ bot(j), top(i) ∨ top(j))
  if i ≤ j end => j ∪ i
  _ => [i,j]
end

(⊆)(i::Interval, j::Interval) = bot(i) ≥ bot(j) && top(i) ≤ top(j)
(⊇)(i::Interval, j::Interval) = bot(i) ≤ bot(j) && top(j) ≥ top(i)

###

abstract type IntervalEmbedding end

struct ExceptionStrictIntervalEmbedding <: Exception
  dom::Interval
  codom::Interval
end

Base.showerror(io::IO, e::ExceptionStrictIntervalEmbedding) = print(io, "The domain ", e.dom, " is not within the codomain ", e.codom)

struct StrictIntervalEmbedding <: IntervalEmbedding
  dom::Interval
  codom::Interval
  function StrictIntervalEmbedding(dom::Interval, codom::Interval)
    dom ⊆ codom ? new(dom, codom) : throw(ExceptionStrictIntervalEmbedding(dom, codom))
  end
end

@instance ThCategory{Interval, StrictIntervalEmbedding} begin
  dom(f::StrictIntervalEmbedding) = f.dom
  codom(f::StrictIntervalEmbedding) = f.codom
  id(i::Interval) = StrictIntervalEmbedding(i, i)
  function compose(f::StrictIntervalEmbedding, g::StrictIntervalEmbedding)
    StrictIntervalEmbedding(dom(f), codom(g))
  end
end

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
end

dom(f::WeakIntervalEmbedding) = f.dom
codom(f::WeakIntervalEmbedding) = f.codom

"""
Distinguished from the category of intervals and their strict embeddings, we implement the category of Intervals (which we call "loose interval embeddings") as defined by Schultz, Spivak, and Vasilakopoulou in "Dynamical systems and sheaves."

setting: dynamical systems
"""
@instance ThCategory{Interval, WeakIntervalEmbedding} begin
  dom(f::WeakIntervalEmbedding) = f.dom
  codom(f::WeakIntervalEmbedding) = f.codom
  id(i::Interval) = WeakIntervalEmbedding(i, i, 0)
  function compose(f::WeakIntervalEmbedding, g::WeakIntervalEmbedding)
    WeakIntervalEmbedding(dom(f), codom(g), f.λ + g.λ)
  end
end

# since the hom-set between two intervals is itself an interval, it is also internal
struct WeakIntervalHomset
  dom::Interval
  codom::Interval
  homset::Interval
  function WeakIntervalHomset(dom::Interval, codom::Interval)
    new(dom, codom, Interval(∂(codom-dom)...))
  end
end

# empty struct  
abstract type SmallCatSize <: CatSize end
struct IntervalCat <: Category{Interval, IntervalEmbedding, SmallCatSize} end

# TODO how can we reference categories we instantiated?
struct StrictIntervalCat <: Category{Interval, StrictIntervalEmbedding, SmallCatSize} end
struct WeakIntervalCat <: Category{Interval, WeakIntervalEmbedding, SmallCatSize} end

# We can see a functor between Weak and Strict Interval Embeddings
struct IntervalFunctor <: Functor{StrictIntervalCat, WeakIntervalCat} end
dom(::IntervalFunctor) = StrictIntervalCat
codom(::IntervalFunctor) = WeakIntervalCat
ob_map(::IntervalFunctor, i::Interval) = i
hom_map(::IntervalFunctor, f::StrictIntervalEmbedding) = WeakIntervalCat(f.dom, f.codom, 0)
# as a callable functor this would be: IntervalFunctor = Functor(identity, f->(v->v[f.(dom(f))]), OppositeCat(FinSetCat()), FinVect())

# from JPF/sheaves

# coproduct(A, B; kw...) = colimit(ObjectPair(A, B); kw...)
# colimit(diagram; kw...) = colimit(diagram_type(diagram), diagram; kw...)

# TODO is disjoint
colimit(d::ObjectPair{Interval}) = merge(map(enumerate(x.objects)) do (i, x)
                                             Dict(i => x)
                                         end...)

struct IntervalCat <: Category{Interval, IntervalEmbedding, SmallCatSize} end
struct FinVect <: Category{FinSet, Function, SmallCatSize} end

a22 = Interval(2)
a12 = Interval(1,2)
a23 = Interval(2,3)
f = StrictIntervalEmbedding(a22, a12)
g = StrictIntervalEmbedding(a22, a23)
S = Span(f, g)
# apex == (2,2); legs == [f, g]

# colimit cover of [2,2] is just colimit(Span)
ColimCover(S) 

# TODO this will be dispatched over discrete or continuous
pcover(i::Interval, p::Number) = p ∈ i ? (Interval(bot(i), p), Interval(p, top(i))) : error("Need exception type")

struct JohnstoneCoverage <: AbstractCoverage end

function is_coverage(::JohnstoneCoverage, S::ColimCover, object)
  apex(S) == object
end

"""
This returns all possible Johnstone coverages (i.e., 2-partitions) of an interval.
"""
discover(i::Interval) = pcover.(Ref(i), bot(i):(top(i)-1))

"""
"By definition, a sheaf (resp. cosheaf) on the Johnstone coverage is simply a presheaf which takes each
cover (a partition of an interval) to a limit (resp. colimit)."
"""
struct CoSheaf{T<:AbstractCoverage,F<:Functor} <: AbstractSheaf
  coverage::T
  functor::F
end

coverage(s::CoSheaf) = s.coverage
functor(s::CoSheaf) = s.functor

function randomgraph()
  v = rand(1:9, 1)[1]
  e = rand(1:9, 1)[1]
  @acset Graph begin
    V = v
    E = e
    src = rand(1:v, e)
    tgt = rand(1:v, e)
  end
end

struct FStrictIvlRandGraph <: Functor{StrictIntervalCat, Graph} end
ob_map(::FStrictIvlRandGraph, i::Interval) = randomgraph()
hom_map(::FStrictIvlRandGraph, f::StrictIntervalEmbedding) =


# pushout(f, g; kw...) = colimit(Span(f, g); kw...)
# pushout(fs::AbstractVector; kw...) = colimit(Multispan(fs); kw...)

"""

"""
colimit(s::Multispan{Interval, StrictIntervalEmbedding}) = 
Interval(bot(s.legs.data[1].codom), top(s.legs.data[2].codom)) 


# supposing we finished the sheaf construction
# TODO need a functor

abstract type Narrative end

CumulativeSheaf = CoSheaf(JohnstoneTopology(), CovariantFunctor())
PersistentSheaf = Sheaf(JohnstoneTopology(), ContravariantFunctor())





end
