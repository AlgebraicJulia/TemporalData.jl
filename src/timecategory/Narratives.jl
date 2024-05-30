module Narratives

using Reexport

include("IntervalSite/IntervalSite.jl")
# include("SheafSite.jl")

@reexport using .IntervalSite

abstract type Narrative end

end
