""" Some description of this package
"""
module TemporalData

# AlgebraicJulia dependencies
using Catlab

# Other dependencies
using Reexport
using MLStyle

include("timecategory/IntervalSite.jl")
# include("narratives/Narratives.jl")

@reexport using .IntervalSite
# @reexport using .Narratives

end

