""" Some description of this package
"""
module TemporalData

export DiscreteTime, ContinuousTime, ob, hom

# AlgebraicJulia dependencies
using Catlab
import Catlab.Theories: ob, hom

# Other dependencies
using Reexport
using MLStyle

include("timecategory/IntervalSite.jl")
include("narratives/Narratives.jl")

@reexport using .IntervalSite
@reexport using .Narratives

# """ The site of discrete time

# The category of Strict Embeddings of Discrete (Int64) Intervals equipped with the Johnstone Coverage.
# """
@site DiscreteTime <: StrictIntervalCat{Int64} begin
    cover(fs::Vector{Hom}) = Cover(Cospan(fs...))
    cover(x::Ob) = Cover(Hom(Ob(bot(x)), x), Hom(x, x))
    cover(x::Ob, p::Int) = Cospan(Hom.([Ob(bot(x), p), Ob(p, top(x))], Ref(Ob(x)))...)
    iscovering(U::Cov) = apex(U) ⊆ coproduct(feet(U)) 
    refine(U::Cov, f::Hom) = Hom.(pullback.(legs(U), Ref(f)), Ref(dom(f)))
    Base.show(io::IO, U::Cov) = print(io, "DiscreteTime($(apex(U)), $(legs(U)))")
end

# """ The site of continuous time

# The category of Strict Embeddings of Continuous (Float64) Intervals equipped with the Johnstone Coverage.
# """
@site ContinuousTime <: StrictIntervalCat{Float64} begin
    cover(fs::Vector{Hom}) = Cover(Cospan(fs...))
    cover(x::Ob) = Cover(Hom(Ob(bot(x)), x))
    iscovering(U::Cov) = apex(U) ⊆ coproduct(feet(U))
  
    refine(U::Cov, f::Hom) = Hom.(pullback.(legs(U), Ref(f)), Ref(dom(f)))
end

export cover, iscovering, refine

end

