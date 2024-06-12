using TemporalData
using Test
#
using Catlab

@testset "Coverings" begin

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

jx = Cover(DiscreteTime(), [SIE(Interval(1, 5), Interval(1, 20)), SIE(Interval(5, 20), Interval(1, 20))]);
jy = Cover(DiscreteTime(), [SIE(Interval(5, 17), Interval(5, 20)), SIE(Interval(17,20), Interval(5,20))]);
jz = Cover(DiscreteTime(), [SIE(Interval(1, 3), Interval(1, 10)), SIE(Interval(3, 10), Interval(1, 10))]);
jz1 = Cover(DiscreteTime(), [SIE(Interval(2, 3), Interval(2,9)), SIE(Interval(3, 9), Interval(2,9))]);
jz2 = Cover(DiscreteTime(), [SIE(Interval(2, 4), Interval(2,9)), SIE(Interval(4, 9), Interval(2,9))]);

_110 = Interval(1, 10)
_00x = SIE(Interval(1, 3), _110)
_00y = SIE(Interval(3,10), _110)
_cxy = Cospan(_00x, _00y);
_jxy = Cover(DiscreteTime(), _cxy)

_029 = Interval(2, 9)
_00z = SIE(Interval(2, 4), _029)
_00w = SIE(Interval(4, 9), _029)
_czw = Cospan(_00z, _00w);
_jzw = Cover(DiscreteTime(), _czw)

@test apex(_jzw) → apex(_jxy)

# should fail
# @test _jzw ≤ _jxy

g = SIE(Interval(7, 20), Interval(1, 20))
ref1 = refine(jx, g)
# ref2 = refine(jz, jz1)


CspU = Cospan(SIE(Interval(1,5),Interval(1,10)), SIE(Interval(5,10),Interval(1,10)))
CspV = Cospan(SIE(Interval(1,5),Interval(1,6)), SIE(Interval(5,6), Interval(1,6)))
g = SIE(Interval(1,6),Interval(1,10))

# Consider the cospans as covers
CovU = Cover(DiscreteTime(), CspU)
CovV = Cover(DiscreteTime(), CspV)

@test covers(CovU)
@test covers(CovV)
@test CovV ≤ CovU # true

# this should pass
CovUincl=refine(CovU, SIE(Interval(1,6),Interval(1,10)))
# CovUV=refine(CovU, CovV)

CspW=Cospan(SIE(Interval(1,4),Interval(1,10)), SIE(Interval(4,6),Interval(1,10)), SIE(Interval(6,10),Interval(1,10)))

Csp20=Cospan(SIE(Interval(1,10),Interval(1,20)), SIE(Interval(2,9),Interval(1,20)), SIE(Interval(10,20),Interval(1,20)))

## TEST OUR ABILITY TO CHECK REFINEMENT ON PARTITION COVERS
PC110 = PartitionCover(DiscreteTime(), Interval(1, 10), [1, 3, 5, 10])
PC13 = PartitionCover(DiscreteTime(), Interval(1,  3), [1, 2, 3])
@test PC13 ≤ PC110 # this should pass
#
PC29 = PartitionCover(DiscreteTime(), Interval(2, 9), [2, 4, 9])
@test (PC29 ≤ PC110) == false # this should fail
## END

end
