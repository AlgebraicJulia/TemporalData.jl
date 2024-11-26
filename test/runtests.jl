using Test

# @testset "Code Quality (Aqua.jl)" begin
#   include("aqua.jl")
# end

# @testset "Core" begin
#   include("core.jl")
# end

@testset "Interval" begin
  include("intervals.jl")
end

@testset "Sheaves" begin
  include("sheaves.jl")
end
