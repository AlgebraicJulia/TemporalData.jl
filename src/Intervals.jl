module Intervals

export Interval, StrictIntervalEmbedding, LooseIntervalEmbedding, LooseIntervalHomset, embed, compose, τ, isembedded

# Base
import Base: min, max, (+), (-), (≤), (≥), (<), (>), (<<), (>>), (⊆), (⊇), (∈), length

# AlgebraicJulia dependencies
using Catlab
import Catlab: top, (∧), (∨)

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

struct ExceptionStrictIntervalEmbedding <: Exception
  dom::Interval
  codom::Interval
end

Base.showerror(io::IO, e::ExceptionStrictIntervalEmbedding) = print(io, "The domain ", e.dom, " is not within the codomain ", e.codom)

struct StrictIntervalEmbedding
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

struct ExceptionLooseIntervalEmbedding <: Exception
  dom::Interval
  codom::Interval
  λ::Number
end

Base.showerror(io::IO, e::ExceptionLooseIntervalEmbedding) =
print(io, "The domain ", e.dom, " translated by ", e.λ, " becomes ", translate(e.dom, e.λ), " which is not within the codomain ", e.codom)

struct LooseIntervalEmbedding
  dom::Interval
  codom::Interval
  λ::Number
  function LooseIntervalEmbedding(dom::Interval, codom::Interval, λ::Number)
    τ(dom, λ) ⊆ codom ? new(dom, codom, λ) : throw(ExceptionLooseIntervalEmbedding(dom, codom, λ))
  end 
end

"""

"""
@instance ThCategory{Interval, LooseIntervalEmbedding} begin
  dom(f::LooseIntervalEmbedding) = f.dom
  codom(f::LooseIntervalEmbedding) = f.codom
  id(i::Interval) = LooseIntervalEmbedding(i, i, 0)
  function compose(f::LooseIntervalEmbedding, g::LooseIntervalEmbedding)
    LooseIntervalEmbedding(dom(f), codom(g), f.λ + g.λ)
  end
end

# since the hom-set between two intervals is itself an interval, it is also internal
struct LooseIntervalHomset
  dom::Interval
  codom::Interval
  homset::Interval
  function LooseIntervalHomset(dom::Interval, codom::Interval)
    new(dom, codom, Interval(∂(codom-dom)...))
  end
end

end
