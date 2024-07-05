module DataConsumption

export PairIterator, AbstractTemporalData, TemporalZigZag, getindex, SchVETemporalGraph, VETemporalGraph, make_sheaf

# AlgebraicJulia dependencies 
using Catlab
using ACSets
using ACSets.ADTs
using CombinatorialSpaces

# other dependencies
using MLStyle
using MLStyle.Modules.AST
using Reexport

using ...IntervalSite

import Base: getindex

abstract type AbstractTemporalData end



# schema for temporal graph 
SchVETemporalGraph = BasicSchema([:V,:E], [(:src,:E,:V),(:tgt,:E,:V)],
    [:Duration, :VTime, :ETime, :VLabel, :ELabel],
		[(:duration, :V, :Duration), (:vlabel, :V, :VLabel), (:vtime, :V, :VTime)
    ,(:elabel, :E, :ELabel), (:etime, :E, :ETime)])

# 
@acset_type VETemporalGraph(SchVETemporalGraph, index=[:src,:tgt])

# this should be constructed by a functor from DiscreteTime to target category 
DiscreteTimeGraph = VETemporalGraph{Int, Interval{Int}, StrictIntervalEmbedding{Int}, Graph, ACSetTransformation};

function make_sheaf(spans::Vector{Multispan{Ob, Hom, K}}) where {Ob, Hom, K}
  X = DiscreteTimeGraph();
  foreach(enumerate(spans)) do (t, span)
    # add apex
    add_part!(X, :V, duration = 2, vlabel = apex(span), vtime = Interval(t, t+1))
    # add feet
    vs = map(enumerate(feet(span))) do (k, foot)
      add_part!(X, :V, duration = 1, vlabel = foot, vtime = Interval(t+k-1))
    end
    # add legs
    foreach(legs(span)) do leg
      add_part!(X, :E, elabel = leg, etime = SIE(Interval(t), Interval(t,t+1)), src = vs[1], tgt = vs[2])
    end
  end
  return X
end

function make_sheaf(cospans::Vector{Multicospan{Ob, Hom, K}}) where {Ob, Hom, K}
  X = DiscreteTimeGraph();
  foreach(enumerate(cospans)) do (t, cospan)
    # add apex
    add_part!(X, :V, duration = 2, vlabel = apex(cospan), vtime = Interval(t, t+1))
    # add feet
    vs = map(enumerate(feet(cospan))) do (k, foot)
      add_part!(X, :V, duration = 1, vlabel = foot, vtime = Interval(t+k-1))
    end
    # add legs
    foreach(legs(cospan)) do leg
      add_part!(X, :E, elabel = leg, etime = SIE(Interval(t), Interval(t,t+1)), src = vs[1], tgt = vs[2])
    end
  end
  return X
end

# get(X::DiscreteTimeGraph, src, tgt) = 

@data DoFlag begin
  DoValidation
  DoNothing
end

# we define a Pair Iterator for validating data pairwise
struct PairIterator{T}; data::Vector{T} end
Base.iterate(iter::PairIterator, state::Int=1) = state < length(iter.data) ? ((iter.data[state], iter.data[state+1]), state+1) : nothing
Base.IteratorSize(::Type{PairIterator}) = Base.HasLength()
Base.length(iter::PairIterator) = max(0, length(iter.data) - 1)

# TIME
@present SchGraphTime <: SchGraph begin
  Time::AttrType
  V_Time::Attr(V, Time)
  E_Time::Attr(E, Time)
end

# make a span
# Cover(X::VETemporalGraph{Int, Ob, Hom, T1, T2}, x) where {Ob,Hom,T1,T2} = x

# incident(X, Interval(2,2), :vtime)

# ####


# ZIGZAG VIEW
# We receive intervals of information

struct ExceptionSpanMismatch{T} <: Exception
  val1::T
  val2::T
end
Base.showerror(io::IOBuffer, e::ExceptionSpanMismatch{T}) where T = print(io, "$(e.val1) does not match $(e.val2)")
checkmatch(dom,codom) = dom(f) == codom(f) || throw(ExceptionSpanMismatch(dom,codom))

"""
1 <--a-- (1,2) --b--> 2, 2 <--c-- (2,3) --d--> 3, 3 <--e-- ...
"""
struct TemporalZigZag{Apex,Hom,Legs} <: AbstractTemporalData
  spans::Vector{Multispan{Apex,Hom,Legs}}
  function TemporalZigZag(spans::Vector{Multispan{Apex,Hom,Legs}}) where {Apex,Hom,Legs}
    new{Apex,Hom,Legs}(spans)
  end
  function TemporalZigZag(spans::Vector{Multispan{Apex,Hom,Legs}}, DoValidation::DoFlag) where {Apex,Hom,Legs}
    filtered = filter(collect(PairIterator(spans))) do (s,t)
      feet(s)[2] == feet(t)[1]
    end
    # destructuring has performance issue
    xs = collect(zip(filtered...))[2][2]
    new{Apex,Hom,Legs}([xs...])
  end
end
# the generic type signature is essential the diagram 

spans(zz::TemporalZigZag{Apex,Hom,Legs}) where {Apex,Hom,Legs} = zz.spans

gettime(zz::TemporalZigZag{Apex,Hom,Legs}, t::Int) where {Apex,Hom,Legs} = first(feet(getindex(spans(zz), t)))

# a pair of linked cospans induces a span
# a pair of linked spans induces a cospan

#      1,3*  2,4*  3,5*
#   1,2   2,3   3,4   4,5
# 1     2     3     4     5
# suppose we had 1,3 and 3,4 to make 1,4. we know 2,4 --> 1,4  has a cover by refinment, since 3 cuts 2,4. if F is a cosheaf, then it acts on the cover F(2,3) --> F(2,4) <-- F(3,4) 



getindex(td::TemporalZigZag{T}, keys...) where T = getindex(td.spans, keys...)

"""
1 <--a-- (1,2) --b--> 2 <--c-- (2,3) --d--> 3 <-- ...
"""
struct TemporalList <: AbstractTemporalData
  morphisms::Vector{<:ACSetTransformation}
  function TemporalList(morphisms::Vector{<:ACSetTransformation})
    filtered = filter(collect(enumerate(PairIterator(morphisms)))) do (k,(f,g))
      isodd(k) ? dom(f) == dom(g) : codom(f) == codom(g) # Morphism condition
    end
    _, (_, xs) = collect(zip(filtered...))
    new([xs...])
  end
end

# tempo = ACSetSpec(
#   :(VETemporalGraph{Int,Interval{Int},StrictIntervalEmbedding{Int},Symbol,Symbol}),
# 	[Statement(:V, [Kwarg(:duration, Value(1)), 
# 									Kwarg(:vlabel, Value(:a)), 
# 									Kwarg(:vtime, Value(Interval(1)))])]);



# function consume_cospans(cospans::Vector{Cospan})
#   # consume spans
#   stmts = [];
#   foreach(enumerate(spans)) do (t, span) 
#     # contribute apex
#     push!(stmts, Statement(:V, [Kwarg(:duration, Value(2))
#                               ,Kwarg(:vlabel, Value(apex(span)))
#                               ,Kwarg(:vtime, Value(Interval(t,t+1)))]));
#     # contribute legs and feet
#     foreach(legs(span)) do leg
#       # add leg
#       push!(stmts, 
#       Statement(:E, [Kwarg(:elabel, Value(leg))
#                      ,Kwarg(:etime, Value(SIE(Interval(t), Interval(t,t+1))))
#                     ]));
#       # add its feet
#       foreach(enumerate(feet(span))) do (k, foot) 
#         push!(stmts, Statement(:V, [Kwarg(:duration, Value(1))
#                                 ,Kwarg(:vlabel, Value(foot))
#                                 ,Kwarg(:vtime, Value(Interval(t+k-1)))]));
#       end
#     end
#   end
# end
# spec = ACSetSpec(:(VETemporalGraph{Int,Interval{Int},StrictIntervalEmbedding{Int}
#                                    ,Graph, ACSetTransformation}), stmts);

# g = construct(VETemporalGraph{Int, Interval{Int}, StrictIntervalEmbedding{Int}
#                               ,Graph, ACSetTransformation}, spec)


# struct Timestamps <: AbstractTemporalData
  # timestamps::Vector{T}
# end

##

@present SchTime(FreeSchema) begin
  Time::Ob
  Duration::Ob
  starttime::Hom(Duration, Time)
  endtime::Hom(Duration, Time)
end

@acset_type Timeline(SchTime, index=[:starttime, :endtime])

t = Timeline()

macro tempo(body)
  tempo_impl(body, __module__)
end

function tempo_impl(body, __module__)
  name, Schema = @matchast body quote
    $schema => (schema, getfield(__module__, schema))
    _ => nothing
  end
  _x = [Expr(:(::), Symbol(string(λ) * "_interval"), Expr(:call, :Attr, λ, :Time)) for λ ∈ Schema.generators[:Ob]]
	quote
		@present $(Symbol(string(name) * "_Time")) <: $name begin
		  Time::AttrType
		  Duration::AttrType
		  $(_x...)
	  end
	end
end

# LOAD MODULES

include("DataGraphs.jl")

@reexport using .DataGraphs


end
