""" Some description of this package
"""
module TemporalData

# AlgebraicJulia dependencies
using Catlab

# Other dependencies
using Reexport
using MLStyle

include("Intervals.jl")

@reexport using .Intervals

end


