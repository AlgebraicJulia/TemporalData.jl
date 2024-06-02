using TemporalData

@site DiscreteTime <: StrictIntervalCat{Int} begin
  cover(fs::Vector{Hom}) = Cover(Cospan(fs...))
  cover(x::Ob) = Cover(Hom(Ob(bot(x)), x))
  iscovering(U::Cov) = apex(U) ⊆ coproduct(feet(U))
  
  refine(U::Cov, f::Hom) = Hom.(pullback.(legs(U), Ref(f)), Ref(dom(f)))
  
  Base.show(io::IO, U::Cov) = print(io, "DiscreteTime($(apex(U)), $(legs(U)))")
end

@site ContinuousTime <: StrictIntervalCat{Float64} begin
  cover(fs::Vector{Hom}) = Cover(Cospan(fs...))
  cover(x::Ob) = Cover(Hom(Ob(bot(x)), x))
  iscovering(U::Cov) = apex(U) ⊆ coproduct(feet(U))
  refine(U::Cov, f::Hom) = Hom.(pullback.(legs(U), Ref(f)), Ref(dom(f)))
end

@sheaf (DiscreteTime(), MyFunctor()) begin
  function restrict(s::Section, f::Hom)
    Section(sheaf(s), dom(f), do_hom_map(functor(s), f)(value(s)))
  end
  function extend(U::Cover, ss::Vector{Section})
    
  end
end
