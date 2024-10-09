using ACSets, ACSets.ADTs
using Catlab
import Catlab: graph
using TemporalData
using MLStyle

Typing = @acset Graph begin
    V=2; E=3
    src=[1,1,1]
    tgt=[2,1,1]
end;
# (2,3)↺V_1 --1--> V_2
TypeSchema, _, _ = CatElements.presentation(elements(Typing))
#
@acset_type KnowledgeGraph(TypeSchema)
#
X = Sheaf(DiscreteTime(), KnowledgeGraph)

# time TODO
(i1, i2, i3) = map(x -> Interval(x), 1:3);
i12 = Interval(1, 2); i23 = Interval(2, 3); i13 = Interval(1, 3);
f112 = SIE(i1, i12); f212 = SIE(i2, i12); f223 = SIE(i2, i23); f323 = SIE(i3, i23);
cosp1 = Cospan(codom(f112), f112, f212); cosp2 = Cospan(codom(f223), f223, f323);

gspec = ACSetSpec(:KnowledgeGraph,
                  [Statement(:V_1, []), Statement(:V_1, []), Statement(:V_1, []),
                   Statement(:V_2, []), Statement(:V_2, []),
                   Statement(:E_1, [Kwarg(:src_E_1, Value(1)), Kwarg(:tgt_E_1, Value(2))])
    ]
)
g = construct(KnowledgeGraph, gspec)


# ...time 1
g1 = @acset KnowledgeGraph begin
    # people
    V_1=3
    # jobs
    V_2=2
    # job-having
    E_1=3
    src_E_1=[1,2,3]
    tgt_E_1=[2,1,1]
    # love
    E_2=1
    src_E_2=[1]
    tgt_E_2=[2]
    # despises
    E_3=1
    src_E_3=[2]
    tgt_E_3=[3]
end
# ...time 2: E(2,4) → E(2,5)
g2 = @acset KnowledgeGraph begin
    # people, jobs
    V_1=3; V_2=2
    # job-having
    E_1=3
    src_E_1=[1,2,3] # person
    tgt_E_1=[2,2,1] # job
    # love
    E_2=1
    src_E_2=[1] # person loves
    tgt_E_2=[2] # person
    # despises
    E_3=1
    src_E_3=[2] # person despises
    tgt_E_3=[3] # person
end
# ...time 3: eindex (3,3) → (3,2)
g3 = @acset KnowledgeGraph begin
    # people, jobs
    V_1=3; V_2=2
    # job-having
    E_1=3
    src_E_1=[1,2,3] # person
    tgt_E_1=[2,2,1] # job
    # love
    E_2=2
    src_E_2=[1,2] # person loves
    tgt_E_2=[2,3] # person
    # despises
    E_3=0
    src_E_3=[] # person despises
    tgt_E_3=[] # person
end
# ...time 1-2
g12 = @acset KnowledgeGraph begin
    # people, jobs
    V_1=3; V_2=2
    # job-having
    E_1=2
    src_E_1=[1,3]
    tgt_E_1=[1,2]
    # love
    E_2=1
    src_E_2=[1]
    tgt_E_2=[2]
    # despises
    E_3=1
    src_E_3=[2]
    tgt_E_3=[3]
end
# ... and time 2-3
g23 = @acset KnowledgeGraph begin
    # people, jobs
    V_1=3; V_2=2;
    # job-having
    E_1=3
    src_E_1=[1,2,3] # person
    tgt_E_1=[2,2,1]
    # love
    E_2=1
    src_E_2=[1]
    tgt_E_2=[2]
    # despises
    E_3=0
    src_E_3=[]
    tgt_E_3=[]
end

# constructing morphisms
hom12_1=homomorphism(g12,g1,monic=true)
hom12_2=homomorphism(g12,g2,monic=true)
hom23_2=homomorphism(g23,g2,monic=true)
hom23_3=homomorphism(g23,g3,monic=true)

# constructing spans
span1=Span(hom12_1,hom12_2);
span2=Span(hom23_2,hom23_3);

# add the data described by Span1 and Span2 at times Cospan1 and Cospan2
insert!(X, cosp1, span1);
insert!(X, cosp2, span2);

# a Section is like a query, but retrieves the result into a struct
Section(X, i12)

# inserting only a time computes and stores the value
insert!(X, i13)

##
#remove!(X, i3, true)
#insert!(X, i13) # round trips

##
#remove!(X, i13, false)
#add_data!(X, i13) # does not round-trip

## MERGING
#g12b = @acset KnowledgeGraph begin
#    # people, jobs
#    V_1=3; V_2=2
#    # job-having
#    E_1=2
#    src_E_1=[1,3]
#    tgt_E_1=[1,2]
#    # love
#    E_2=1
#    src_E_2=[1]
#    tgt_E_2=[2]
#    # despises
#    E_3=0
#    src_E_3=[]
#    tgt_E_3=[]
#end

#hom12_1b=homomorphism(g12b,g1,monic=true)
#hom12_2b=homomorphism(g12b,g2,monic=true)

## span
#span1b=Span(hom12_1b,hom12_2b);

#add_data!(X, cosp1, span1b);
