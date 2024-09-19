using Catlab
using StructuredDecompositions
using StructuredDecompositions.Decompositions 
using StructuredDecompositions.FunctorUtils

abstract type AbstractFunctor end

# submonic diagram in C of shape J
# d : J → C which preserves monics and whose domain is a finite category with all monic arrows

# subMon: Cᵒᵖ → Set
# c --> { Λ(d) | colimit(d)=c for submonic d } ⋃ { {f} | f: a → c iso }

# Structured Decomposition (SD) is a generalized relation on a collection of objects in a category

# K-valued SD d: ∫G → K

# Relate compositional structure of inputs of a computational problem to a corresponding compositional structure of the Solution Spaces of the problem.

# For any small adhesively cocomplete category C, we can define a subfunctor Dcmp < SubMon
# c --> { Λ(d) | colim(d)=c and d∈𝔇ₘ(C) } ⋃ {{f} | f: a → c iso }

# EXAMPLE

# the decomposition space
@site (Graph, Decomposition)



# the problem space
@sheaf Coloring

K(n) = complete_graph(Graph, n)

# Coloring : ComputationalProblem :: Sheaf
struct Coloring <: AbstractFunctor
    n::Int
    f::Function
    function Coloring(n::Int)
        new(n, g -> homomorphisms(g, K(n)))
    end
end

# f is a sheaf
(c::Coloring)(x::Graph) = FinSet(c.f(x))
(c::Coloring)(f::ACSetTransformation) = FinFunction(λ → compose(f,λ), c(codom(f)), c(dom(f)))
# notice the contravariance in action

# example

G1 = @acset Graph begin
    V=5
    E=5
    src=[1,2,3,3,4]
    tgt=[2,3,4,5,5]
end
# A 12
G12 = @acset Graph begin V=1; end
# Bag 2
G2 = @acset Graph begin
    V=7
    E=12
    src=[1,2,3,4,5,6,1,7,7,7,7,2]
    tgt=[2,3,4,5,6,1,5,1,6,5,3,4]
end
G23 = @acset Graph begin
    V=3
    E=2
    src=[1,2]
    tgt=[2,3]
end
G3 = @acset Graph begin
    V=7
    E=6
    src=[1,2,3,5,4,4]
    tgt=[3,3,4,4,6,7]
end
G31 = @acset Graph begin V=2; end

shape = @acset Graph begin
    V=3
    E=3
    src=[1,2,3]
    tgt=[2,3,1]
end

Γ=FinDomFunctor(
    Dict(1=>G1,2=>G2,3=>G3,4=>G12,5=>G23,6=>G31),
    Dict(1=>ACSetTransformation(G12, G1, V=[1]),
         2=>ACSetTransformation(G12, G2, V=[6]),
         3=>ACSetTransformation(G23, G2, V=[1,6,5]), # error
         4=>ACSetTransformation(G23, G3, V=[6,4,5]), # error
         5=>ACSetTransformation(G31, G3, V=[1,2]),
         6=>ACSetTransformation(G31, G3, V=[3,4])
    ),
    ∫(shape));

# example

# bag 1
H1 = @acset Graph begin
    V=3
    E=2
    src=[1,2]
    tgt=[2,3]
end
# A 1,2
H12 = @acset Graph begin
    V=2
end
# bag 2
H2 = @acset Graph begin
    V=4
    E=3
    src=[1,2,3]
    tgt=[2,3,4]
end
# A 2,3
H23 = @acset Graph begin
    V=1
end
# bag 3
H3 = @acset Graph begin
    V=2
    E=1
    src=[1]
    tgt=[2]
end
# 
shape = @acset Graph begin
    V = 3
    E = 2
    src = [1,2]
    tgt = [2,3]
end

Γ=FinDomFunctor(
    Dict(1=>H1,2=>H2,3=>H3,4=>H12,5=>H23),
    Dict(1=>ACSetTransformation(H12, H1, V=[1,3]),
         2=>ACSetTransformation(H23, H2, V=[1]),
         3=>ACSetTransformation(H12, H2, V=[4,1]),
         4=>ACSetTransformation(H23, H3, V=[1])
    ),
    ∫(shape));

# this yields a decomposition on a graph
Dcmp=StrDecomp(shape, Γ)

colorings = Coloring(2)(shape)

# now calculate H for a given decomposition, in shape !

# example
G = @acset Graph begin
  V = 5
  E = 6
  src = [1, 2, 1, 4, 5, 4]
  tgt = [2, 3, 3, 3, 3, 5]
end

colorings = Coloring(2)(G)
