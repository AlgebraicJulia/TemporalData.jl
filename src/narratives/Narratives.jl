module Narratives

using Catlab

using Reexport

abstract type Narrative end

struct CumulativeNarrative <: Narrative
  cospans::Vector{Cospan}
end

struct PersistentNarrative <: Narrative
  spans::Vector{Span}
end

end
