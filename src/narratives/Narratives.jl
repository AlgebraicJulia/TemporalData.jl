module Narratives

using Catlab

using Reexport

include("SheafSite.jl")

@reexport using .SheafSite

abstract type Narrative end

struct CumulativeNarrative <: Narrative
  cospans::Vector{Cospan}
end

struct PersistentNarrative <: Narrative
  spans::Vector{Span}
end

end
