using ACSets
using Catlab
import Catlab: graph
using TemporalData
#
using MLStyle
using Colors

# TODO can we write some convenience method?
@present SchLGraph(FreeSchema) begin
    E::Ob
    V::Ob
    src::Hom(E, V)
    tgt::Hom(E, V)
    (VL, EL)::AttrType
    edge_label::Attr(E, EL)
    vertex_label::Attr(V, VL)
end;
@acset_type LGraph_Generic(SchLGraph, index=[:src, :tgt])
const LGraph = LGraph_Generic{String, String}

# we need to LGraph/Schema
Typing = @acset LGraph begin
    V=2
    E=3
    src=[1,1,1]
    tgt=[2,1,1]
    edge_label=["has job", "love", "hate"]
    vertex_label=["Person", "Job"]
end;

# TODO does this preserve labelings?
SchTyping, _, _ =CatElements.presentation(elements(Schema))

@acset_type KnowledgeGraph(y)


##############

# let's instantiate a sheaf for LGraph
sheaf = Sheaf(DiscreteTime(), LGraph);

# we will seed data for three time steps. 
(i1, i2, i3) = map(x -> Interval(x), 1:3);
i12 = Interval(1, 2); i23 = Interval(2, 3); i13 = Interval(1, 3);
f112 = SIE(i1, i12); f212 = SIE(i2, i12); f223 = SIE(i2, i23); f323 = SIE(i3, i23);
cosp1 = Cospan(codom(f112), f112, f212); cosp2 = Cospan(codom(f223), f223, f323);
# TODO I want a convenience function to generate this

# create data for
# ...time 1
g1 = @acset LGraph begin
    V=5
    E=5
    src=[1,1,2,2,3]
    tgt=[2,5,3,4,4]
end
# first vertex goes to first vertex-label, etc., etc.
g1_vindex=[1,1,1,2,2]; g1_eindex=[2,1,3,1,1]
G1=Slice(ACSetTransformation(g1, Schema, E=g1_eindex, V=g1_vindex))
# ...time 2: E(2,4) → E(2,5)
g2 = @acset LGraph begin
    V=5
    E=5
    src=[1,1,2,2,3]
    tgt=[2,5,3,5,4]
end
g2_vindex=[1,1,1,2,2]; g2_eindex=[2,1,3,1,1]
G2=Slice(ACSetTransformation(g2, Schema, E=g2_eindex, V=g2_vindex))
# ...time 3: eindex (3,3) → (3,2)
g3 = @acset LGraph begin
    V=5
    E=5
    src=[1,1,2,2,3]
    tgt=[2,5,3,5,4]
end
g3_vindex=[1,1,1,2,2]; g3_eindex=[2,1,2,1,1]
G3=Slice(ACSetTransformation(g3, Schema, E=g3_eindex, V=g3_vindex))
# ...time 1-2
g12 = @acset LGraph begin
    V=5
    E=4
    src=[1,1,2,3]
    tgt=[2,5,3,4]
end
g12_vindex=[1,1,1,2,2]; g12_eindex=[2,1,3,1];
G12=Slice(ACSetTransformation(g12, Schema, E=g12_eindex, V=g12_vindex))
# ... and time 2-3
g23 = @acset LGraph begin
    V=5
    E=3
    src=[1,1,3]
    tgt=[2,5,4]
end
g23_vindex=[1,1,1,2,2]; g23_eindex=[2,1,1];
G23=Slice(ACSetTransformation(g23, Schema, E=g23_eindex, V=g23_vindex))

# constructing morphisms
hom12_1=homomorphism(g12,g1,monic=true)
hom12_2=homomorphism(g12,g2,monic=true)
hom23_2=homomorphism(g23,g2,monic=true)
hom23_3=homomorphism(g23,g3,monic=true)
#
slicehom12_1=SliceHom(G12,G1,hom12_1);
slicehom12_2=SliceHom(G12,G2,hom12_2);
slicehom23_2=SliceHom(G23,G2,hom23_2);
slicehom23_3=SliceHom(G23,G3,hom23_3);
# we are ignoring this for now

# TODO we should valid that these are the right arrow

# constructing spans
span1=Span(slicehom12_1,slicehom12_2);
span2=Span(slicehom23_2,slicehom23_3);
# span1=Span(hom12_1,hom12_2);
# span2=Span(hom23_2,hom23_3);

# Let's pause to understand what is going on here. Each component of the span is a Slice construction.
@assert span1.apex.slice.dom == g12
@assert span1.apex.slice.codom == Schema
# what connects the apex to its slice? 
@assert span1.apex.slice.components.E == FinFunction(g12_eindex, g12.parts.E.val, Schema.parts.E.val)

# TODO add a Slice
add_data!(sheaf, cosp1, span1);
add_data!(sheaf, cosp2, span2);

Section(sheaf, i12)

add_data!(sheaf, i13)
