using Catlab
using ACSets
using ACSets.ADTs
using CombinatorialSpaces

using MLStyle
using MLStyle.Modules.AST

# we define a Pair Iterator for validating data pairwise
struct PairIterator{T}
  data::Vector{T}
end

Base.iterate(iter::PairIterator, state::Int=1) = state < length(iter.data) ? ((iter.data[state], iter.data[state+1]), state+1) : nothing
Base.IteratorSize(::Type{PairIterator}) = Base.HasLength()
Base.length(iter::PairIterator) = max(0, length(iter.data) - 1)

# TIME
@present SchGraphTime <: SchGraph begin
  Time::AttrType
  V_Time::Attr(V, Time)
  E_Time::Attr(E, Time)
end

# DATA
square_0 = @acset Graph begin
  V = 4
  E = 4
  src = [1,2,3,4]
  tgt = [2,3,4,1]
end
square_1 = @acset Graph begin
  V = 4
  E = 4
  src = [1,2,3,4]
  tgt = [3,1,4,2]
end
square_2 = @acset Graph begin
  V = 4
  E = 4
  src = [1,2,3,4]
  tgt = [2,3,4,1]
end
square_3 = @acset Graph begin
  V = 4
  E = 4
  src = [1,2,3,4]
  tgt = [3,1,4,2]
end
square_4 = @acset Graph begin
  V = 4
  E = 4
  src = [1,2,3,4]
  tgt = [2,3,4,1]
end
sqs = [square_0, square_1, square_2, square_3, square_4]

# span-like: TODO this is not a real span. just testing pairwise iteration in constructor 
f1 = ACSetTransformation((V=[1,2,3,4], E=[2,3,4,1]), square_1, square_0);
f2 = ACSetTransformation((V=[1,2,3,4], E=[2,3,4,1]), square_1, square_2);
f3 = ACSetTransformation((V=[1,2,3,4], E=[2,3,4,1]), square_3, square_2);
f4 = ACSetTransformation((V=[1,2,3,4], E=[2,3,4,1]), square_3, square_4);
spans = [Span(f1,f2),Span(f3,f4)];

# morphisms
g1 = ACSetTransformation((V=[1,2,3,4], E=[2,3,4,1]), square_0, square_1);
g2 = ACSetTransformation((V=[1,2,3,4], E=[2,3,4,1]), square_1, square_2);
g3 = ACSetTransformation((V=[1,2,3,4], E=[2,3,4,1]), square_2, square_3);
g4 = ACSetTransformation((V=[1,2,3,4], E=[2,3,4,1]), square_3, square_4);
morphisms = [g1, g2, g3, g4];

xs = map(square -> collect(zip(square[:, :src], square[:, :tgt])), sqs)

abstract type AbstractTemporalData end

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
struct TemporalZigZag{T} <: AbstractTemporalData
  spans::Vector{Multispan{T}}
  function TemporalZigZag(spans::Vector{Multispan{T}}) where T
    filtered = filter(collect(PairIterator(spans))) do (s,t)
      feet(s)[2] == feet(t)[1]
    end
    _, (_, xs) = collect(zip(filtered...))
    new{T}([out...])
  end
end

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

struct Timestamps <: AbstractTemporalData
  timestamps::Vector{T}
end


zip(square[:, :src], square[:, :tgt])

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



# consume spans,

## QUERY SANDBOX
 
# square_0.subparts[:src, :tgt].m
merge(getfield.(getfield.(Ref(square_0.subparts), [:src, :tgt]), :m)...)

merge(getfield.(getfield.(Ref(squares..subparts), [:src, :tgt]), :m)...)
endpoints(g, e) = g[e, :src] => g[e,:tgt]

# merge(square_0.subparts.[:src, :tgt].m...)
# @select m @from s0.subparts..[:src, 

# s0.subparts..[src, tgt].m
# getfield.(getfield.(Ref(s0.subparts), [:src, :tgt]), :m)
macro select(body)
	
	parse_query = @λ begin
		e :: Expr -> @match e begin
			Expr(:call, :.., 
					 Expr(:., array, field), 
					 Expr(:., 



# s0.subparts.[src, tgt].m
parse_query = @λ begin
	# A..fields
	:($A.[$(fields...)]) => getfield
	Expr(:call, :., A, fields...) => getfield.(Ref(A), fields)
	Expr(:call, :.., A, Expr(:vect, fields...)) => 

# A.fields = getfield.(Ref(A), fields)
Expr(:., :A, Expr(:

# A.
Expr(:call, :.., :A, :field)


Expr(:call, :.., 

Expr
  head: Symbol call
  args: Array{Any}((3,))
    1: Symbol ..
    2: Expr
      head: Symbol .
      args: Array{Any}((2,))
        1: Symbol A
        2: QuoteNode
          value: Symbol subparts
    3: Expr
      head: Symbol .
      args: Array{Any}((2,))
        1: Expr
          head: Symbol vect
          args: Array{Any}((2,))
            1: Symbol src
            2: Symbol tgt
        2: QuoteNode
          value: Symbol m

