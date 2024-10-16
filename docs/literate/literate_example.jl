# AlgebraicJulia dependencies
using ACSets
using Catlab
using TemporalData
# other dependencies
using MLStyle

@present SchLGraph <: SchGraph begin
  L::Ob
  label::Hom(V,L)
end;

@acset_type LGraph(SchLGraph, index=[:src,:tgt,:label]) <: AbstractGraph

# use functorial data migration
to_graph(g::LGraph) = begin
  h = Graph(nparts(g,:V))
  for e in edges(g)
    add_edge!(h, g[e, :src], g[e,:tgt])
  end
  return h
end

# This demonstration will reproduce two examples of time-varying graphs from "Towards a Unified Theory of Time-varying Data." Let's instantiate a sheaf where graphs are indexed by discrete time intervals:
dtg1 = Sheaf(DiscreteTime(), LGraph);
dtg2 = Sheaf(DiscreteTime(), LGraph);

# We define a set of graphs using the @acset macro. 
G0 = @acset LGraph begin 
    V = 4; E = 4; L = 4;
    src = [1,2,3,4]; tgt = [2,3,4,1]; 
    label = [1,2,3,4] 
end
G1 = @acset LGraph begin 
    V = 4; E = 4; L = 4;
    src = [1,2,3,4]; tgt = [3,4,1,2]; 
    label = [1,2,3,4] 
end
G2 = @acset LGraph begin 
    V = 4; E = 4; L = 4;
    src = [1,1,4,4]; tgt = [2,3,2,3]; 
    label = [1,2,3,4] 
end
G01 = @acset LGraph begin 
    V = 4; E = 0; L = 4;
    src = []; tgt = []; 
    label = [1,2,3,4] 
end
G12 = @acset LGraph begin 
    V = 4; E = 0; L = 4;
    src = []; tgt = []; 
    label = [1,2,3,4] 
end

# We can see from Figure 1.b that it is a persistent narrative. Let's construct the data by specifying homomorphisms between our duration-1 ("snapshots") and duration-1 data.
hom01_0 = homomorphisms(G01, G0, monic=true);
hom01_1 = homomorphisms(G01, G1, monic=true);
hom12_1 = homomorphisms(G12, G1, monic=true);
hom12_2 = homomorphisms(G12, G2, monic=true);

# These assemble into a vector of Spans nicely
span1 = Span(hom01_0, hom01_1); span2 = Span(hom12_1, hom12_2);
spans1 = [span1, span2];

# Let's add the Spans to our Sheaf
add_data!(dtg1, spans1)
# TODO there is a duplicate Interval(2, 2) added to the graph

(i1, i2, i3) = map(x -> Interval(x), 1:3);
i12 = Interval(1, 2); i13 = Interval(1, 3);
f112 = SIE(i1, i12); f212 = SIE(i2, i12);
cospan1 = Cospan(f112, f212);

# Let's verify that the values at times 1, 2, and 3 
# are the first, second, and third graphs
@assert only(get(dtg1, i1)) == G0
# @test_broken only(get(dtg1, i2)) == G1
@assert only(get(dtg1, i3)) == G2

# should return the ACSetTransformation G01 --> G0
@assert only(get(dtg1, SIE(i1, i12))) == hom01_0

# should return the graph over Interval(1,2) 
@assert only(get(dtg1, i12)) == G01

# Now with the semantics of Sections. Sections are constructors which store the sheaf, the domain, and the value which lives over that domain.
σ = U -> Section(dtg1, U)
@assert only(value(σ(i1))) == G0

# should return Any[] but ought to return nothing!
get(dtg1, i13)

# this should return the times for G01 and G12, as they are identical graphs
get(dtg1, apex(span1))

# let's verify the feet of the span are G0 and G1
@assert feet(span1) == [G0, G1]

# Recall that `span1` and `span2` are multispans of graphs. We expect that their underlying indices would be a cospan of integers
get(dtg1, span1)
get(dtg1, span2)

# verify that the middle span
i23 = Interval(2,3)
middle = Span(SIE(i2, i12), SIE(i2, i23))
res = get(dtg1, middle)

@assert apex(res) == G1
@assert legs(res) == [hom01_1, hom12_1]
@assert feet(res) == [G01, G12] 

# get the "middle" on the intervals
span1 = Span(SIE(i2, i12), SIE(i2, i23))
result = get(dtg1, span1) # cospan

# compute pullback
pb = limit(result); # TODO

# this should return Interval(1) and Interval(2)
σ.(feet(span1)) 

# this returns the objects lying over Interval(1)
σ(i1)

# this returns the objects  
σ(SIE(i1, i12))

# # we want this to return the pullback of the cospan
Section(dtg1, middle)

# RESTRICTIONS

hom1_12=SIE(i1,i12)

# restriction holds σ → σ
Restriction(σ(hom1_12), σ(hom1_12))
# restriction holds 

