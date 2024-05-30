""" Some description of this package
"""
module TemporalData

# AlgebraicJulia dependencies
using Catlab

# Other dependencies
using Reexport
using MLStyle

include("timecategory/Narratives.jl")

@reexport using .Narratives

end

