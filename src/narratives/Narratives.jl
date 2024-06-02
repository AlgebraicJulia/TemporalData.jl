module Narratives

using Catlab

using Reexport

abstract type Narrative end

struct CumulativeNarrative <: Narrative
  cospans::Vector{Cospan}

  function CumulativeNarrative(data::DiscreteData)
    map(x -> Section(FIdentity, x...), enumerate(data))
  end
  function CumulativeNarrative(data::ContinuousData)
    map((t, v) -> Section(FIdentity, t, v), data)
  end
end



struct PersistentNarrative <: Narrative
  spans::Vector{Span}
end

end
