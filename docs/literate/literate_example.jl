using TemporalData

# AlgebraicJulia dependencies
using ACSets, ACSets.ADTs
using Catlab

# other dependencies
using MLStyle

# This demonstration will reproduce two examples of time-varying graphs from "Towards a Unified Theory of Time-varying Data." Let's instantiate a sheaf where graphs are indexed by discrete time intervals:
dtg = Sheaf(DiscreteTime(), Graph);

# We define a set of graphs using the @acset macro. 
_G0 = @acset Graph begin V = 4; E = 4; src = [1,2,3,4]; tgt = [2,3,4,1] end;
_G1 = @acset Graph begin V = 4; E = 4; src = [1,2,3,4]; tgt = [3,4,1,2] end;
_G2 = @acset Graph begin V = 4; E = 4; src = [1,1,4,4]; tgt = [2,3,2,3] end;

_G01 = @acset Graph begin V = 4; E = 0; src = []; tgt = [] end;
_G12 = copy(_G1);

# We can see from Figure 1.b that it is a persistent narrative. Let's construct the sed data by specifying homomorphisms between our duration-1 ("snapshots") and duration-1 data.
_0f10 = homomorphism(_G01, _G0)
_0f11 = homomorphism(_G01, _G1)
_1f12 = homomorphism(_G12, _G1)
_2f12 = homomorphism(_G12, _G2)
_spans = [Span(_0f10, _0f11), Span(_1f12, _2f12)];

# Our Sheaf constructor 
persistent_sheaf = Sheaf(FMySheaf(), _spans);

# Figure 2.c. has different duration-1 data.
_H01 = @acset Graph begin V = 4; E = 6; src = [1,2,3,4,1,2]; tgt = [2,3,4,1,3,4] end;
_H12 = copy(_G2);

_0g10 = homomorphism(_G0, _H01);
_0g11 = homomorphism(_G1, _H01);
_1g12 = homomorphism(_G1, _H12);
_2g12 = homomorphism(_G2, _H12);
_cospans = [Cospan(_0g10, _0g11), Cospan(_1g12, _g12)]

# It is technically possible to reuse the original sheaf we created.
cumulative_sheaf = Sheaf(FMySheaf(), _cospans);

# Let's also define the set of graph morphisms
_f1 = ACSetTransformation((V=[1,2,3,4], E=[2,3,4,1]), _sq1, _sq0);
_f2 = ACSetTransformation((V=[1,2,3,4], E=[2,3,4,1]), _sq1, _sq2);
_f3 = ACSetTransformation((V=[1,2,3,4], E=[2,3,4,1]), _sq3, _sq2);
_f4 = ACSetTransformation((V=[1,2,3,4], E=[2,3,4,1]), _sq3, _sq4);
_spans = [Span(_f1, _f2), Span(_f3, _f4)];

# Let's make the sheaf


# another example
_dtg = Sheaf(DiscreteTime(), Graph);

# conjure some data
_sq0 = @acset Graph begin V = 4; E = 4; src = [1,2,3,4]; tgt = [2,3,4,1] end;
_sq1 = @acset Graph begin V = 4; E = 4; src = [1,2,3,4]; tgt = [3,1,4,2] end;
_sq2 = @acset Graph begin V = 4; E = 4; src = [1,2,3,4]; tgt = [2,3,4,1] end;
_sq3 = @acset Graph begin V = 4; E = 4; src = [1,2,3,4]; tgt = [3,1,4,2] end;
_sq4 = @acset Graph begin V = 4; E = 4; src = [1,2,3,4]; tgt = [2,3,4,1] end;
sqs = [_sq0, _sq1, _sq2, _sq3, _sq4];
#
_f1 = ACSetTransformation((V=[1,2,3,4], E=[2,3,4,1]), _sq1, _sq0);
_f2 = ACSetTransformation((V=[1,2,3,4], E=[2,3,4,1]), _sq1, _sq2);
_f3 = ACSetTransformation((V=[1,2,3,4], E=[2,3,4,1]), _sq3, _sq2);
_f4 = ACSetTransformation((V=[1,2,3,4], E=[2,3,4,1]), _sq3, _sq4);
_spans = [Span(_f1, _f2), Span(_f3, _f4)];

# let's add our data to the acset
add_data!(_dtg, _spans);

#  
_i1 = SIE(Interval(1), Interval(1,2));
_i2 = SIE(Interval(2), Interval(1,2));
_c = Cospan(_i1,_i2)

# 
get(_dtg, _i1)
get(_dtg, _i2)

# this should return nothing
get(_dtg, Interval(1,3))

# this should return 
get!(_dtg, Interval(1,3))

getindex(_dtg, _c)

_j1 = SIE(Interval(2), Interval(1,2))
_j2 = SIE(Interval(2), Interval(2,3))
_s = Span(_j1, _j2)

getindex(_dtg, _s)
