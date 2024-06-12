using Catlab
using ACSets
using ACSets.ADTs
using CombinatorialSpaces

abstract type AbstractTemporalData end

# ...as spans

struct DataSpan <: AbstractTemporalData
  data::Dict
end


# ...as an acset

@present SchTime(FreeSchema) begin
  Time::Ob
  Duration::Ob
  starttime::Hom(Duration, Time)
  endtime::Hom(Duration, Time)
end

@acset_type Timeline(SchTime, index=[:starttime, :endtime])

# macro 
macro join(body) begin
  @matchast body quote
    A ⨝ B => (A, B)
    _ => error("AAA!!")
  end
end

function augment(X::Schema)
  @present _X <: 
end


# SAMPLE DATA

# Recall that the labeled graph 

# SchLabeledGraph = BasicSchema([:E,:V], [(:src,:E,:V),(:tgt,:E,:V)], [:L], [(:label,:V,:L)])
# @acset_type LabeledGraph(SchLabeledGraph, index=[:src,:tgt])

gspec = ACSetSpec(
    :(LabeledGraph{Symbol}),
    [
        Statement(:V, [Kwarg(:label, Value(:a))])
        Statement(:V, [Kwarg(:label, Value(:b))])
        Statement(:V, [Kwarg(:label, Value(:c))])
        Statement(:E, [Value(1), Value(3)])
        Statement(:E, [Value(2), Value(3)])
    ]
)
