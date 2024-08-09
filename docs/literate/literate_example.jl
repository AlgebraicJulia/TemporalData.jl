# using Revise
using TemporalData

# AlgebraicJulia dependencies
using ACSets, ACSets.ADTs
using Catlab

# other dependencies
using MLStyle

# This demonstration will reproduce two examples of time-varying graphs from "Towards a Unified Theory of Time-varying Data." Let's instantiate a sheaf where graphs are indexed by discrete time intervals:
dtg1 = Sheaf(DiscreteTime(), Graph);

# We define a set of graphs using the @acset macro. 
G0 = @acset Graph begin V = 4; E = 4; src = [1,2,3,4]; tgt = [2,3,4,1] end;
G1 = @acset Graph begin V = 4; E = 4; src = [1,2,3,4]; tgt = [3,4,1,2] end;
G2 = @acset Graph begin V = 4; E = 4; src = [1,1,4,4]; tgt = [2,3,2,3] end;

G01 = @acset Graph begin V = 4; E = 0; src = []; tgt = [] end;
G12 = @acset Graph begin V = 4; E = 0; src = []; tgt = [] end;

# We can see from Figure 1.b that it is a persistent narrative. Let's construct the data by specifying homomorphisms between our duration-1 ("snapshots") and duration-1 data.
hom01_0 = homomorphism(G01, G0);
hom01_1 = homomorphism(G01, G1);
hom12_1 = homomorphism(G12, G1);
hom12_2 = homomorphism(G12, G2);

# These assemble into a vector of Spans nicely
span1 = Span(hom01_0, hom01_1); span2 = Span(hom12_1, hom12_2);
spans1 = [span1, span2];

# Let's add the Spans to our Sheaf
add_data!(dtg1, spans1)
# TODO there is a duplicate Interval(2, 2) added to the graph

(i1, i2, i3) = map(x -> Interval(x), 1:3)
i12 = Interval(1, 2); i13 = Interval(1, 3)

@assert get(dtg1, i1)[1] == G0
@assert get(dtg1, i2)[1] == G1
@assert get(dtg1, i3)[1] == G2

# should return the ACSetTransformation G01 --> G0
@assert get(dtg1, SIE(i1, i12))[1] == hom01_0

# should return the graph over Interval(1,2) 
@assert get(dtg1, i12)[1] == G01

# should return Any[] but ought to return nothing!
get(dtg1, i13)

# this should return the times for G01 and G12, as they are identical graphs
get(dtg1, apex(span1))

get(dtg1, span1)
get(dtg1, span2)

# let's verify the feet of the span are G0 and G1
@assert feet(span1) == [G0, G1]

# this should return Interval(1) and Interval(2)
get.(Ref(dtg1), feet(span1)) 

# this returns the objects lying over Interval(1)
Section(dtg1, i1)

# this returns the objects  
Section(dtg1, SIE(i1, i12))

# # we want this to return the pullback of the cospan
# get!(dtg, Interval(1, 3))

# Our Sheaf constructor 
persistent_sheaf = Sheaf(DiscreteTime(), Graph);

# Figure 2.c. has different duration-1 data.
H01 = @acset Graph begin V = 4; E = 6; src = [1,2,3,4,1,2]; tgt = [2,3,4,1,3,4] end;
H12 = @acset Graph begin V = 4; E = 6; src = [1,2,3,4,1,2]; tgt = [2,3,4,1,3,4] end;
 
_0g10 = homomorphism(G0, H01);
_0g11 = homomorphism(G1, H01);
_1g12 = homomorphism(G1, H12);
_2g12 = homomorphism(G2, H12);

# These ACSetTransforms may also may good 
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
