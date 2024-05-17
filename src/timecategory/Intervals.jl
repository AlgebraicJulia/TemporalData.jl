"""
The category of intervals is the twisted arrow category of a poset. We explicitly implement closed intervals.
"""
module AlgebraicIntervals

export Interval, τ, isembedded, dom, codom, bot, top, downset, joinsemilattice, jsl, isdiagonal

# Base
import Base: min, max, (+), (-), (≤), (≥), (<), (>), (<<), (>>), (∪), (∩), (⊆), (⊇), (∈), length, range

# AlgebraicJulia dependencies
import Catlab: top, (∧), (∨), dom, codom
import Catlab.CategoricalAlgebra.Categories: CatSize
using Catlab

# Other dependencies
using MLStyle

# TODO Interval is a DeltaSet

# TODO error handling
# (..)(xs::AbstractArray, n::Symbol) = getfield.(xs, n)

# (..)(ts::NTuple{N, T}, n::Symbol) where {N, T} = getfield.(ts, n) 

struct ExceptionInterval <: Exception
  bot::Number
  top::Number
end

Base.showerror(io::IO, e::ExceptionInterval) = print(io, "Malformed interval: the first component must bounded from above by the second, but received ", e.bot, " and ", e.top)

# abstract type IntervalOb{T<:Number} <: SetOb{T} end
# struct __Interval{T<:Number} <: IntervalOb{T}
#   bot::T
#   top::T
#   function __Interval(bot::T, top::T) where {T<:Number}
#     bot ≤ top ? new{T}(bot, top) : throw(ExceptionInterval(bot, top))
#   end
#   function __Interval(bot::T) where {T<:Number}
#     Interval(bot, bot)
#   end
# end


""" Closed intervals in ℝ or ℕ. 

Intervals are important constructions in many mathematical settings, but for simplicity today we implement them as ordered tuples representing closed intervals.
"""
struct Interval{T <: Number}
  bot::T
  top::T

  function Interval(bot::T, top::T) where {T<:Number}
    bot ≤ top ? new{T}(bot, top) : throw(ExceptionInterval(bot, top))
  end
  function Interval(bot::T) where {T<:Number}
    Interval(bot, bot)
  end
end

Base.show(io::IO, i::Interval) = print(io, "[$(i.bot), $(i.top)]")

# accessors
top(i::Interval) = i.top
bot(i::Interval) = i.bot

# TODO this is inelegant but intends to capture  
# function Base.iterate(range::Interval{T}, state=range.bot) where T
#     if state > top(range)
#         return nothing
#     end
#     result = state, state + (T <: Int ? 1 : 0.005)
#     return result
# end

# range of an interval
range(i::Interval{Int}) = bot(i):top(i)

# boundary of interval
∂(i::Interval) = (bot(i), top(i))

lower(i::Interval) = isdiagonal(i) ? bot(i) : i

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
τ(i::Interval, λ::Number) = embed(λ) + i
τ(λ::Number, i::Interval) = i + embed(λ)

# XXX this convenience seems unused
($)(fs::Tuple{Function, Function}, x::Interval) = map(f -> f(x), fs)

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
  if i << j end => nothing 
  if i < j end => Interval(bot(j), top(i))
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
jsl(n::Int) = [Interval(i,i+k) for i∈1:n, k∈1:(n-1) if i+k≤n]

downset(x::Interval{Int}) = [Interval(i,i+j) for i∈bot(x):top(x), j∈0:(top(x)-bot(x)) if i+j≤top(x)]
downset(x::Interval{Float64}) = Interval(SIE(bot(x), top(x))) 


# TODO is this Kosaraju's algorithm?
# breadth-first search of covering
# function ameoba!(graph::Graph, I::Interval)
#   I_connected, I_disconnected = I, Vector{Interval}()
#   for c ∈ graph.CC
#     @match _ begin
#       if c ∩ I end => begin
#         push!(graph.V, c, I)
#         push!(I_disconnected, c)
#       end
#       if c ⊆ I || I ⊆ c end => begin
#         push!(graph.V, c, I)
#         I_connected = I_connected ∪ c
#       end
#       _ => nothing
#     end
#   end
# end

end
