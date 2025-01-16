using TemporalData
import TemporalData: add!
using Catlab

using CSV
using DataFrames
using MLStyle

const DATA = joinpath(@__DIR__, "docs", "literate", "epidemiology"); # path for data

#= This is a matrix represents relationships between people. Contacts are local; they reflect proximity. In this adjacency matrix a static network communicates infection to their immediate neighbors.
=#
adj_data=CSV.read(joinpath(DATA, "E_2024.10.09_14.21.16.517_adjacency.csv"), DataFrame);
adj = Matrix(adj_data[:,2:end]);

# Time | InfectiveID | SusceptibleID
#=
Infective is person with disease (src)
Susceptible ID is receiver (tgt)
=#
df = CSV.read(joinpath(DATA, "E_2024.10.09_14.21.16.517_infectionlog.csv"), DataFrame);

#= OBJECTIVE:

Summarize for different intervals, "roll up" over different intervals (opens) a graph who infected whom. This graph describes the transmission graph. It would approximate the static proximity graph, but there may be people connected in the adjacency matrix but never infected. 
Accretes these graphs into larger who-infected-who graphs and transmission networks.

At any one time, what plays out over a month. People transmitting to others, different infections. Some things disconnected between months, ...

For a given edge, the source of the graph is the infector. tgt is infected.
=#

# Question:
#   1. is there a margin of error in time?


# we don't yet have resolution, so we invent one.
df[!, :Time] .= floor.(df[!, :Time])

label(g::LabeledGraph) = g.subparts.label.m

# short for "conditionally add!", this function accepts a labeled graph, row, and column.
function condadd!(g, row, col)
    @match findfirst(==(row[col]), label(g).v) begin
        ::Nothing => add_part!(g, :V, label=row[col])
        id => id
    end
end

function to_lgraph(df::DataFrame)
    g = @acset LabeledGraph{Int} begin end
    foreach(eachrow(df[!, [:SusceptibleID, :InfectiveID]])) do row
        src = condadd!(g, row, :InfectiveID)
        tgt = condadd!(g, row, :SusceptibleID)
        add_part!(g, :E, src=src, tgt=tgt)
    end 
    return g
end

function TemporalData.add!(X::Sheaf, df::DataFrame)
    foreach(0.0:50.0) do t
        add!(X, Interval(Int(t)), to_lgraph(filter(:Time => x -> x == t, df)))
    end 
end

X = Sheaf(DiscreteTime(), LabeledGraph{Int})
add!(X, df)
