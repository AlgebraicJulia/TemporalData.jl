using ACSets
using Catlab
using TemporalData
using StructuredDecompositions.Decompositions
using StructuredDecompositions.FunctorUtils

# In "Deciding Sheaves on Presheaves," sites with "decomposition topologies" have certain affordances for linear-type dynamic programming routines.

# We achieve this horizontal generality by adopting a categorial perspective which allows
# us to show that: 
#   (1) structured decompositions (a recent, abstract generalization of many graph
# decompositions) define Grothendieck topologies on categories of data (adhesive categories) and
# that 
#   (2) any computational problem which can be represented as a sheaf with respect to these
# topologies can be decided in linear time on classes of inputs which admit decompositions of
# bounded width and whose decomposition shapes have bounded feedback vertex number.

# DEFINE A DECOMPOSITION
# Let's review StructuredDecompositions. We'll define a few graphs...
# ...bag 1
H₁ = @acset Graph begin
  V = 3
  E = 2
  src = [1, 2]
  tgt = [2, 3]
end
# ...adhesion 1,2
H₁₂ = @acset Graph begin
  V = 2
end
# ...bag 2
H₂ = @acset Graph begin
  V = 4
  E = 3
  src = [1, 2, 3]
  tgt = [2, 3, 4]
end
# ...adhesion 2,3
H₂₃ = @acset Graph begin
  V = 1
end
# ...bag 3
H₃ = @acset Graph begin
  V = 2
  E = 1
  src = [1]
  tgt = [2]
end
# ...with shape
G = @acset Graph begin
  V = 3
  E = 2
  src = [1, 2]
  tgt = [2, 3]
end
# ...the functor
Γ₀ = Dict(1 => H₁, 2 => H₂, 3 => H₃, 4 => H₁₂, 5 => H₂₃)
Γ = FinDomFunctor(
  Γ₀,
  Dict(
    1 => ACSetTransformation(Γ₀[4], Γ₀[1], V=[1, 3]),
    2 => ACSetTransformation(Γ₀[5], Γ₀[2], V=[1]   ),
    3 => ACSetTransformation(Γ₀[4], Γ₀[2], V=[4, 1]),
    4 => ACSetTransformation(Γ₀[5], Γ₀[3], V=[1]   )
  ), ∫(G))
# ...the decomposition
bigdecomp = StrDecomp(G, Γ)
# ob(colimit(bigdecomp))

# DECIDING SHEAVES
# ...bag 1
H₁ = @acset Graph begin
  V = 3
  E = 2
  src = [1, 2]
  tgt = [2, 3]
end
# ...adhesion 1,2
H₁₂ = @acset Graph begin
  V = 2
end
# ...bag 2
H₂ = @acset Graph begin
  V = 4
  E = 3
  src = [1, 2, 3]
  tgt = [2, 3, 4]
end
# ...with shape
Gₛ = @acset Graph begin
  V = 2
  E = 1
  src = [1]
  tgt = [2]
end
Γₛ⁰ = Dict(1 => H₁, 2 => H₂, 3 => H₁₂)
Γₛ = FinDomFunctor(
  Γₛ⁰,
  Dict(
    1 => ACSetTransformation(Γₛ⁰[3], Γₛ⁰[1], V=[1, 3]),
    2 => ACSetTransformation(Γₛ⁰[3], Γₛ⁰[2], V=[4, 1]),
  ), ∫(Gₛ))
my_decomp   = StrDecomp(Gₛ, Γₛ)
ob(colimit(my_decomp))

# ...bag 1
H₁ = @acset Graph begin
  V = 3
  E = 2
  src = [1, 2]
  tgt = [2, 3]
end
# adhesion 1,2
H₁₂ = @acset Graph begin
  V = 2
end
# bag 2
H₂ = @acset Graph begin
  V = 4
  E = 3
  src = [1, 2, 3]
  tgt = [2, 3, 4]
end
# the shape of the decomposition
Gₛ = @acset Graph begin
  V = 2
  E = 1
  src = [1]
  tgt = [2]
end
# ∫(Gₛ) produces a finitely-presented category
# build a functor from ∫G --> FinSet
Γₛ⁰ = Dict(1 => H₁, 2 => H₂, 3 => H₁₂)
Γₛ = FinDomFunctor(
  # ob map
  Γₛ⁰,
  # hom map
  Dict(
    1 => ACSetTransformation(Γₛ⁰[3], Γₛ⁰[1], V=[1, 3]),
    2 => ACSetTransformation(Γₛ⁰[3], Γₛ⁰[2], V=[4, 1]),
  ),
  ∫(Gₛ)
)
# labeling of Gₛ by objects and spans of FinSet
my_decomp = StrDecomp(Gₛ, Γₛ)
ob(colimit(my_decomp))
# E src tgt
# 1  4   1
# 2  1   5
# 3  5   2
# 4  2   3
# 5  3   4


# ...bag 1
H₁ = @acset Graph begin
  V=3
  E=2
  src=[1, 2]
  tgt=[2, 3]
end;
# ...adhesion 1,2
H₁₂ = @acset Graph begin
  V=2
end;
# ...bag 2
H₂ = @acset Graph begin
  V=4
  E=3
  src=[1, 2, 3]
  tgt=[2, 3, 4]
end;
# ...adhesion 2,3
H₂₃ = @acset Graph begin
  V=1
end;
# ...bag 3
H₃ = @acset Graph begin
  V=2
  E=1
  src=[1]
  tgt=[2]
end;
# Make the decomposition by specifying a shape
G = @acset Graph begin
  V=2
  E=1
  src=[1]
  tgt=[2]
end;
# 1 -> 2 -> 3
# Take a gander at the category of elements for G. 
∫(G)
# 1 <- 4 -> 2 <- 5 -> 3
# We'll define a functor which sends 
Γ₀ = Dict(1 => H₁, 2 => H₂, 3 => H₃, 4 => H₁₂, 5 => H₂₃)
Γ = FinDomFunctor(
  Γ₀,
  Dict(
    # H₁₂ -> H₁
    1 => ACSetTransformation(Γ₀[4], Γ₀[1], V=[1, 3]),
    # H₂₃ -> H₂
    2 => ACSetTransformation(Γ₀[5], Γ₀[2], V=[1]   ),
    # H₁₂ -> H₂
    3 => ACSetTransformation(Γ₀[4], Γ₀[2], V=[4, 1]),
    # H₂₃ -> H₃
    4 => ACSetTransformation(Γ₀[5], Γ₀[3], V=[1]   )
  ), ∫(G))
# We can see this aligns with
# H₁ <- H₁₂ -> H₂ <- H₂₃ -> H₃
# the decomposition
bigdecomp = StrDecomp(G, Γ)
ob(colimit(bigdecomp))



# Make the decomposition by specifying a shape
T = @acset Graph begin
  V=3
  E=2
  src=[1, 2]
  tgt=[2, 3]
end;
# 1 -> 2 -> 3
# Take a gander at the category of elements for G. 
∫(T)
# 1 <- 4 -> 2 <- 5 -> 3
# We'll define a functor which sends 
Γ₀ = Dict(1 => H₁, 2 => H₂, 3 => H₃, 4 => H₁₂, 5 => H₂₃)
Γ = FinDomFunctor(
  Γ₀,
  Dict(
    # H₁₂ -> H₁
    1 => ACSetTransformation(Γ₀[4], Γ₀[1], V=[1, 3]),
    # H₂₃ -> H₂
    2 => ACSetTransformation(Γ₀[5], Γ₀[2], V=[1]   ),
    # H₁₂ -> H₂
    3 => ACSetTransformation(Γ₀[4], Γ₀[2], V=[4, 1]),
    # H₂₃ -> H₃
    4 => ACSetTransformation(Γ₀[5], Γ₀[3], V=[1]   )
  ), ∫(T))
# We can see this aligns with
# H₁ <- H₁₂ -> H₂ <- H₂₃ -> H₃
# the decomposition
bigdecomp = StrDecomp(T, Γ)
ob(colimit(bigdecomp))

T = @acset Graph begin
    V=3
    E=2
    src=[1,1]
    tgt=[2,3]
end
# 3 <- 1 -> 2

∫(T)
# 3 <- 5 -> 1 <- 4 -> 2
