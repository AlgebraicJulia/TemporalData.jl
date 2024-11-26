using Revise
using ACSets
using Catlab
using TemporalData
# other dependencies
using MLStyle

# Our Sheaf constructor 
persistent_sheaf = Sheaf(DiscreteTime(), Graph);

# We define a set of graphs using the @acset macro. 
G0 = @acset Graph begin V = 4; E = 4; src = [1,2,3,4]; tgt = [2,3,4,1] end;
G1 = @acset Graph begin V = 4; E = 4; src = [1,2,3,4]; tgt = [3,4,1,2] end;
G2 = @acset Graph begin V = 4; E = 4; src = [1,1,4,4]; tgt = [2,3,2,3] end;
G01 = @acset Graph begin V = 4; E = 0; src = []; tgt = [] end;
G12 = @acset Graph begin V = 4; E = 0; src = []; tgt = [] end;
# TODO can we reuse names from other literate examples?
# i.e. @literate using [file] [names...]

# Figure 2.c. has different duration-1 data.
H01 = @acset Graph begin V = 4; E = 6; src = [1,2,3,4,1,2]; tgt = [2,3,4,1,3,4] end;
H12 = @acset Graph begin V = 4; E = 6; src = [1,2,3,4,1,2]; tgt = [2,3,4,1,3,4] end;
 
hom_0g10 = homomorphism(G0, H01, monic=true);
hom_0g11 = homomorphism(G1, H01);
hom_1g12 = homomorphism(G1, H12);
hom_2g12 = homomorphism(G2, H12);

# These ACSetTransforms may also may good 
cospans = [Cospan(hom_0g10, hom_0g11), Cospan(hom_1g12, hom_g12)]

# It is technically possible to reuse the original sheaf we created.
cumulative_sheaf = Sheaf(FMySheaf(), cospans);

# Let's also define the set of graph morphisms
_f1 = ACSetTransformation((V=[1,2,3,4], E=[2,3,4,1]), _sq1, _sq0);
_f2 = ACSetTransformation((V=[1,2,3,4], E=[2,3,4,1]), _sq1, _sq2);
_f3 = ACSetTransformation((V=[1,2,3,4], E=[2,3,4,1]), _sq3, _sq2);
_f4 = ACSetTransformation((V=[1,2,3,4], E=[2,3,4,1]), _sq3, _sq4);
_spans = [Span(_f1, _f2), Span(_f3, _f4)];

# Let's make the sheaf


# another example
dtg2 = Sheaf(DiscreteTime(), Graph);

# conjure some data
sq0 = @acset Graph begin V = 4; E = 4; src = [1,2,3,4]; tgt = [2,3,4,1] end;
sq1 = @acset Graph begin V = 4; E = 4; src = [1,2,3,4]; tgt = [3,1,4,2] end;
sq2 = @acset Graph begin V = 4; E = 4; src = [1,2,3,4]; tgt = [2,3,4,1] end;
sq3 = @acset Graph begin V = 4; E = 4; src = [1,2,3,4]; tgt = [3,1,4,2] end;
sq4 = @acset Graph begin V = 4; E = 4; src = [1,2,3,4]; tgt = [2,3,4,1] end;
sqs = [sq0, sq1, sq2, sq3, sq4];

# ...and some morphisms!
f1 = ACSetTransformation((V=[1,2,3,4], E=[2,3,4,1]), sq1, sq0);
f2 = ACSetTransformation((V=[1,2,3,4], E=[2,3,4,1]), sq1, sq2);
f3 = ACSetTransformation((V=[1,2,3,4], E=[2,3,4,1]), sq3, sq2);
f4 = ACSetTransformation((V=[1,2,3,4], E=[2,3,4,1]), sq3, sq4);
spans2 = [Span(f1, f2), Span(f3, f4)];

# let's add our data to the acset
add_data!(dtg2, spans2);

#
@assert ob(dtg2) == Interval{Int}
@assert hom(dtg2) == SIE{Int}

# load intervals 
i1 = SIE(Interval(1), Interval(1,2));
i2 = SIE(Interval(2), Interval(1,2));
c = Cospan(i1, i2)

# 
get(dtg2, i1)
get(dtg2, i2)

# this should return nothing
get(dtg2, Interval(1,3))

# this should return 
get!(dtg2, Interval(1,3))

#
getindex(dtg2, c)

# given an interval, return the graph which lives over it
get(dtg2, apex(c))
incident(data(dtg2), apex(c), :vidx), get(dtg2, apex(c))

j1 = SIE(Interval(2), Interval(1,2))
j2 = SIE(Interval(2), Interval(2,3))
s = Span(j1, j2)
