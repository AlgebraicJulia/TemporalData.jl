""" Some description of this package
"""
module TemporalData

# Other dependencies
using Reexport
using MLStyle

include("timecategory/IntervalSite.jl")
include("narratives/Narratives.jl")

@reexport using .IntervalSite
@reexport using .Narratives


end

