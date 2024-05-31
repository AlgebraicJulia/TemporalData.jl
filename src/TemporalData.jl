""" Some description of this package
"""
module TemporalData

# AlgebraicJulia dependencies
using Catlab

# Other dependencies
using Reexport
using MLStyle

include("timecategory/IntervalSite.jl")

@reexport using .IntervalSite

end

