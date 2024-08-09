module Narratives

using Catlab

using Reexport

include("Sheaves/Sheaves.jl")
include("dataconsumption/DataConsumption.jl")

@reexport using .Sheaves
@reexport using .DataConsumption

abstract type Narrative end

end
