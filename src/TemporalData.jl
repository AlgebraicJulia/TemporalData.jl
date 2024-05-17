""" Some description of this package
"""
module TemporalData

# AlgebraicJulia dependencies
using Catlab

# Other dependencies
using Reexport
using MLStyle

include("timecategory/TimeCategory.jl")

@reexport using .TimeCategory

end


