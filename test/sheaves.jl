using ACSets
using Catlab
using TemporalData

using Test

@testset "Test initializing the sheaf" begin
    # Initialize the sheaf
    X = Sheaf(DiscreteTime(),Graph)
    initialize!(X, 1:3)

    # Test for intervals
    for i in 1:3
        @test ismissing(get(X, Interval(i)))  # Check if the interval was assigned `missing`
    end

    # Test for SIEs
    for i in 1:2
        @test ismissing(get(X, SIE(Interval(i), Interval(i, i + 1))))
        @test ismissing(get(X, SIE(Interval(i + 1), Interval(i, i + 1))))
    end
end


Typing = @acset Graph begin
    V=2; E=3
    src=[1,1,1]
    tgt=[2,1,1]
end;
TypeSchema, _, _ = CatElements.presentation(elements(Typing))
@acset_type KnowledgeGraph(TypeSchema)
X = Sheaf(DiscreteTime(), KnowledgeGraph)

(i1, i2, i3) = map(x -> Interval(x), 1:3);
i12 = Interval(1, 2); i23 = Interval(2, 3); i13 = Interval(1, 3);
f112 = SIE(i1, i12); f212 = SIE(i2, i12); f223 = SIE(i2, i23); f323 = SIE(i3, i23);
cosp1 = Cospan(codom(f112), f112, f212); cosp2 = Cospan(codom(f223), f223, f323);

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
add!(X, cosp1, span1);
add!(X, cosp2, span2);

# TESTS

@test all(vlabel(X).v[1:5] .== [g12, g1, g2, g23, g3])
@test all(elabel(X).v[1:4] .== [hom12_1, hom12_2, hom23_2, hom23_3])

@test getid(X, i1) == 2
@test getid(X, i23) == 4
