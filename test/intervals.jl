using TemporalData
using Test
#
using Catlab

_a1 = Interval(1,2)
_a2 = Interval(2,3)
_a3 = Interval(2,4)
_a4 = Interval(6,10)
_a5 = Interval(3,3)

a22 = Interval(2)
a12 = Interval(1,2)
a23 = Interval(2,3)
f = StrictIntervalEmbedding(a22, a12)
g = StrictIntervalEmbedding(a22, a23)
S = Span(f, g)
c = Interval(1, 5)

@testset "Interval Arithmetic" begin

# @test diagonal(0) + _a1 == _a1
# @test τ(embed(1), 2) == _a5
# @test isembedded(embed(3)) == true

# test inclusion
@test 1 ∈ _a1 

end

@testset "Category" begin

_f1 = WeakIntervalEmbedding(_a1, _a4, 5)
_f2 = WeakIntervalEmbedding(_a4, τ(_a4,1), 1)
_f3 = WeakIntervalEmbedding(_a1, τ(_a4,1), 6)

@test compose(_f1,_f2) == _f3

end

