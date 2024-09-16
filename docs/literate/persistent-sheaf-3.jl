# AlgebraicJulia dependencies
using ACSets
using Catlab
using TemporalData
# other dependencies
using MLStyle

(i1, i2, i3) = map(x -> Interval(x), 1:3);
i12 = Interval(1, 2); i23 = Interval(2, 3);
i13 = Interval(1, 3);

f112 = SIE(i1, i12); f212 = SIE(i2, i12);
cosp1 = Cospan(f112, f212);

f223 = SIE(i2, i23); f323 = SIE(i3, i23);
cosp2 = Cospan(f223, f323);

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
hom01_0 = homomorphisms(G01, G0);
hom01_1 = homomorphisms(G01, G1);
hom12_1 = homomorphisms(G12, G1);
hom12_2 = homomorphisms(G12, G2);

# These assemble into a vector of Spans nicely
span1 = Span(hom01_0, hom01_1);
span2 = Span(hom12_1, hom12_2);
spans1 = [span1, span2];

add_data!(dtg1, cosp1, span1);
add_data!(dtg1, cosp2, span2);

#
add_data!(dtg1, i13)

