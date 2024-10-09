module IntervalObjects

# """
# The category of intervals is the twisted arrow category of a poset. We explicitly implement closed intervals.
# """
# module IntervalObjects

export Interval, τ, isembedded, dom, codom, bot, top, downset, joinsemilattice, lowertriangular, isdiagonal, ∩, ∪, ∂, lower

# Base
import Base: min, max, (+), (-), (≤), (≥), (<), (>), (<<), (>>), (∪), (∩), (⊆), (⊇), (∈), length, range

# AlgebraicJulia dependencies
import Catlab: top, (∧), (∨), dom, codom
import Catlab.CategoricalAlgebra.Categories: CatSize
using Catlab

# Other dependencies
using MLStyle

# TODO Interval is a DeltaSet

struct ExceptionInterval <: Exception
  bot::Number
  top::Number
end

Base.showerror(io::IO, e::ExceptionInterval) = print(io, "Malformed interval: the first component must bounded from above by the second, but received ", e.bot, " and ", e.top)

""" Closed intervals in ℝ or ℕ. 

Intervals are important constructions in many mathematical settings, but for simplicity today we implement them as ordered tuples representing closed intervals.
"""
struct Interval{T <: Number}
    bot::T
    top::T
    function Interval{T}(bot::T, top::T) where {T<:Number}
        bot ≤ top ? new{T}(bot, top) : throw(ExceptionInterval(bot, top))
    end
    function Interval{T}(bot::T) where {T<:Number}
        new{T}(bot, bot)
    end
    function Interval(bot::T, top::T) where {T<:Number}
        bot ≤ top ? new{T}(bot, top) : throw(ExceptionInterval(bot, top))
    end
    function Interval(bot::T) where {T<:Number}
        new{T}(bot, bot)
    end
    function Interval(range::UnitRange{T}) where {T<:Number}
        new{I}(first(range), last(range))
    end
end

Interval{Int}(x::Rational) = Interval(Int(floor(x)), Int(ceil(x)))
Interval{Int}(x::Float32) = Interval(Int(floor(x)), Int(ceil(x)))
Interval{Int}(x::Float64) = Interval(Int(floor(x)), Int(ceil(x)))

Base.show(io::IO, i::Interval) = print(io, "[$(i.bot), $(i.top)]")
Base.broadcastable(i::Interval) = Ref(i)

# accessors
top(i::Interval) = i.top
bot(i::Interval) = i.bot

# range of an interval
range(i::Interval{Int}) = bot(i):top(i)

# boundary of interval
∂(i::Interval) = (bot(i), top(i))
export ∂

lower(i::Interval) = isdiagonal(i) ? bot(i) : ∂(i)

# geometry
Base.length(i::Interval) = abs(top(i) - bot(i))

""" Manhattan distance between intervals. """
d(i::Interval, j::Interval) = abs(bot(i)-bot(j)) + abs(top(i)-top(j))

# for intervals on ℝ, equal endpoints is trivial embedding
isdiagonal(i::Interval) = bot(i) == top(i)

# commutative group
(+)(i::Interval, j::Interval) = Interval(bot(i) + bot(j), top(i) + top(j))
(-)(i::Interval, j::Interval) = Interval(bot(i) - bot(j), top(i) - top(j))

"""  τ(i::Interval, λ::Number)::Interval

Applies right-addition by a number λ to the components of the interval, i.e., translation.

"""
τ(i::Interval, λ::Number) = Interval(λ) + i
τ(λ::Number, i::Interval) = i + Interval(λ)

istouching(i::Interval, j::Interval) = top(i) == bot(j)

# subset inclusion
(∈)(x::Number, i::Interval) = x ≥ bot(i) && x ≤ top(i)

# intervals are ordered
(≤)(i::Interval, j::Interval) = bot(i) ≤ bot(j)
(≥)(i::Interval, j::Interval) = top(i) ≥ top(j)
(<)(i::Interval, j::Interval) = bot(i) < bot(j)
(>)(i::Interval, j::Interval) = top(i) > top(j)

# more interval relations.
""" The first interval is "way" below the second.
"""
(<<)(i::Interval, j::Interval) = top(i) < bot(j)

""" The first interval is "way" above the second.
"""
(>>)(i::Interval, j::Interval) = bot(i) > top(j)

# because Numbers are a lattice
(∧)(x::Number, y::Number) = minimum((x,y)) 
(∨)(x::Number, y::Number) = maximum((x,y))

# TODO wrong also we need an exception
(∩)(i::Interval, j::Interval) = @match (i, j) begin
  if i == j end => i
  if i << j || j << i end => nothing
  if bot(i) ≤ bot(j) ≤ top(i) ≤ top(j) end => Interval(bot(j), top(i))
  if bot(j) ≤ bot(i) ≤ top(j) ≤ top(i) end => Interval(bot(i), top(j))
  if i ⊆ j end => i
  if j ⊆ i end => j
  _ => nothing
end

""" Union on intervals either fuses them or returns their array
"""
(∪)(i::Interval, j::Interval) = @match (i, j) begin
  if i == j end => i # this is already captured but we explicitly state it
  if j ≤ i && j ≥ i end => j
  if i ≤ j && i ≥ j end => i
  if i ≤ j && bot(j) ≤ top(i) end => Interval(bot(i) ∧ bot(j), top(i) ∨ top(j))
  if j ≤ i && bot(i) ≤ top(j) end => j ∪ i
  _ => [i,j]
end

# containment operators
(⊆)(i::Interval{T}, j::Interval{T}) where {T <: Number} = bot(i) ≥ bot(j) && top(i) ≤ top(j)
(⊇)(i::Interval{T}, j::Interval{T}) where {T <: Number} = bot(i) ≤ bot(j) && top(j) ≥ top(i)
(⊥)(i::Interval{T}, j::Interval{T}) where {T <: Number} = i ∩ j isa Nothing

joinsemilattice(n::Int) = [Interval(i,i+k) for i∈1:n, k∈0:(n-1) if i+k≤n]

# TODO this ignores the diagonal but needs a better name
lowertriangular(n::Int) = [Interval(i,i+k) for i∈1:n, k∈1:(n-1) if i+k≤n]

downset(x::Interval{Int}) = [Interval(i,i+j) for i∈bot(x):top(x), j∈0:(top(x)-bot(x)) if i+j≤top(x)]
downset(x::Interval{Float64}) = Interval(SIE(bot(x), top(x))) 

end
