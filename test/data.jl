# TODO ramsey
using ACSets, ACSets.ADTs
using Catlab
using TemporalData
# other dependencies
using Test
# DATA
_sq0 = @acset Graph begin
  V = 4
  E = 4
  src = [1,2,3,4]
  tgt = [2,3,4,1]
end;
_sq1 = @acset Graph begin
  V = 4
  E = 4
  src = [1,2,3,4]
  tgt = [3,1,4,2]
end;
_sq2 = @acset Graph begin
  V = 4
  E = 4
  src = [1,2,3,4]
  tgt = [2,3,4,1]
end;
_sq3 = @acset Graph begin
  V = 4
  E = 4
  src = [1,2,3,4]
  tgt = [3,1,4,2]
end;
_sq4 = @acset Graph begin
  V = 4
  E = 4
  src = [1,2,3,4]
  tgt = [2,3,4,1]
end;
sqs = [_sq0, _sq1, _sq2, _sq3, _sq4];
#
f1 = ACSetTransformation((V=[1,2,3,4], E=[2,3,4,1]), _sq1, _sq0);
f2 = ACSetTransformation((V=[1,2,3,4], E=[2,3,4,1]), _sq1, _sq2);
f3 = ACSetTransformation((V=[1,2,3,4], E=[2,3,4,1]), _sq3, _sq2);
f4 = ACSetTransformation((V=[1,2,3,4], E=[2,3,4,1]), _sq3, _sq4);
spans = [Span(f1,f2),Span(f3,f4)];
#
X = make_sheaf(spans);

# get 

# morphisms
_f1 = ACSetTransformation((V=[1,2,3,4], E=[2,3,4,1]), _sq0, _sq1);
_f2 = ACSetTransformation((V=[1,2,3,4], E=[2,3,4,1]), _sq1, _sq2);
_f3 = ACSetTransformation((V=[1,2,3,4], E=[2,3,4,1]), _sq2, _sq3);
_f4 = ACSetTransformation((V=[1,2,3,4], E=[2,3,4,1]), _sq3, _sq4);
morphisms = [_f1, _f2, _f3, _f4];

# schematize a vertex-edge labed graph
SchVELabeledGraph = BasicSchema([:V,:E], [(:src,:E,:V),(:tgt,:E,:V)],
  [:VLabel,:ELabel], [(:vlabel,:V,:VLabel),(:elabel,:E,:ELabel)])
@acset_type VELabeledGraph(SchVELabeledGraph, index=[:src,:tgt])

# zig-zags
SchSemilattice = BasicSchema([:V,:E,:Span]
                             ,[(:src,:E,:V),(:tgt,:E,:V),(:apex,:Cospan,:V)])


SchVETemporalGraph = BasicSchema([:V,:E], [(:src,:E,:V),(:tgt,:E,:V)],
        [:Duration, :VTime, :ETime, :VLabel, :ELabel],
				[(:duration, :V, :Duration), 
				(:vlabel, :V, :VLabel),
				(:vtime, :V, :VTime),
				(:elabel, :E, :ELabel),
				(:etime, :E, :ETime)])
@acset_type VETemporalGraph(SchVETemporalGraph, index=[:src,:tgt])
tempo = ACSetSpec(
  :(VETemporalGraph{Int,Interval{Int},StrictIntervalEmbedding{Int},Symbol,Symbol}),
	[Statement(:V, [Kwarg(:duration, Value(1)), 
									Kwarg(:vlabel, Value(:a)), 
									Kwarg(:vtime, Value(Interval(1)))])]);



# maybe we can have diagram be an enum type
# function add!(t::VETemporalGraph, diagram)
# 	@match diagram begin
# 		Ob(x) => add_part!(t, :V, level=length(x), vlabel=f(x), vtime=x)
# 		Hom(x, y) => begin
# 		  # does x and y exist already? get ids, if not, add them
# 			add_part!(t, :E, src=src, tgt=tgt, etime=x, elabel=x)
# 		end
# 		Cov(x->z<-y) => begin
#       # check homs and then their objects
# 			add_part!(...)
# 		end
# 	end
# end

# BasicSchema(
#   [:V,:E,:Cov],
#   [(:src, :E, :V), (:tgt, :E, :V)], (:apex, :Cov, :V), 

domain = ACSetSpec(
  # the objects and morphisms in a category
  :(VELabeledGraph{Interval{Int},StrictIntervalEmbedding{Int}}),
  [
   # pass in a dictionary of indices (Int) and values (Interval). 
   # We can convert this to a list of statements
   Statement(:V, [Kwarg(:vlabel, Value(Interval(1)))]) # 1
   Statement(:V, [Kwarg(:vlabel, Value(Interval(2)))]) # 2
   Statement(:V, [Kwarg(:vlabel, Value(Interval(1,2)))]) # 3	 
	 #
   Statement(:E, [Kwarg(:elabel, Value(SIE(Interval(1),Interval(1,2))))
                  ,Kwarg(:src, Value(1)), Kwarg(:tgt, Value(3))])
   Statement(:E, [Kwarg(:elabel, Value(SIE(Interval(2),Interval(1,2))))
                  ,Kwarg(:src, Value(2)), Kwarg(:tgt, Value(3))])
  ]
)
_gint = construct(VELabeledGraph{Interval{Int},StrictIntervalEmbedding{Int}}, domain)

ACSetSpec(
  :(VELabeledGraph{Graph,ACSetTransformation}),
  map(morphisms) do f

    Statement(:E, [Kwarg(:elabel, Value(f)), Kwarg(:src, Value(src)), Kwarg(:tgt, Value(tgt))])
  end
)

gspec = ACSetSpec(
    :(_VELabeledGraph{Graph,ACSetTransformation}),
    [
        Statement(:V, [Kwarg(:vlabel, Value(_sq0))])
        Statement(:V, [Kwarg(:vlabel, Value(_sq0))])
        Statement(:V, [Kwarg(:vlabel, Value(_sq0))])
        Statement(:E, [Kwarg(:elabel, Value(_)), Kwarg(:src, Value(1)), Kwarg(:tgt, Value(3))])
        Statement(:E, [Kwarg(:elabel, Value(_sq1)), Kwarg(:src, Value(2)), Kwarg(:tgt, Value(3))])
    ]
)
g = construct(_VELabeledGraph{Graph,Graph}, gspec)

# make random graphs
N = 4; V = 10; E = 10;
out = makerandomgraphs(N, V, E);
# # TODO this will fail since we don't pass in Vs, Es


@site _MySite <: StrictIntervalCat{Int}
X = DataSheaf(_MySite(), out)
_s1 = Section(X, Interval(1))
_s2 = Section(X, Interval(2))
_s12 = Section(X, Interval(1,2))


# level(X) = [x1, ..., xN]

# consider site
# consider data::Vector{J{T}} where J<:Diagram
# @sheaf site data
#   | verify that the diagram J obeys the coverage of the site
#   | verify that the T<:Ob

