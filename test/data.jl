# TODO ramsey
using Revise
# AlgebraicJulia dependencies
using ACSets, ACSets.ADTs
using Catlab
using TemporalData
# other dependencies
using MLStyle
using Test

# FIRST EXAMPLE
@sheaf MySheaf : DiscreteTime --> Graph begin end;

# conjure some data
_sq0 = @acset Graph begin V = 4; E = 4; src = [1,2,3,4]; tgt = [2,3,4,1] end;
_sq1 = @acset Graph begin V = 4; E = 4; src = [1,2,3,4]; tgt = [3,1,4,2] end;
_sq2 = @acset Graph begin V = 4; E = 4; src = [1,2,3,4]; tgt = [2,3,4,1] end;
_sq3 = @acset Graph begin V = 4; E = 4; src = [1,2,3,4]; tgt = [3,1,4,2] end;
_sq4 = @acset Graph begin V = 4; E = 4; src = [1,2,3,4]; tgt = [2,3,4,1] end;
sqs = [_sq0, _sq1, _sq2, _sq3, _sq4];
#
_f1 = ACSetTransformation((V=[1,2,3,4], E=[2,3,4,1]), _sq1, _sq0);
_f2 = ACSetTransformation((V=[1,2,3,4], E=[2,3,4,1]), _sq1, _sq2);
_f3 = ACSetTransformation((V=[1,2,3,4], E=[2,3,4,1]), _sq3, _sq2);
_f4 = ACSetTransformation((V=[1,2,3,4], E=[2,3,4,1]), _sq3, _sq4);
_spans = [Span(_f1, _f2), Span(_f3, _f4)];

# TODO sort the edges 1-2, 2-3

function makesheaf(functor::Functor, X::Data, spans::AbstractArray{Multispan{Ob,Hom,K}}) where {Data<:ACSet,Ob,Hom,K}
  foreach(enumerate(spans)) do (t, span)
    # add apex
    _apex = add_part!(X, :V, vlabel = apex(span), vidx = Interval(t, t+1))
    # add feet
    _vs = map(enumerate(feet(span))) do (k, foot)
      add_part!(X, :V, vlabel = foot, vidx = Interval(t+k-1))
    end
    # add legs
    foreach(enumerate(legs(span))) do (k, leg)
      add_part!(X, :E, elabel = leg, eidx = SIE(Interval(t+k-1), Interval(t,t+1)), src = _vs[k], tgt = _apex)
    end
  end
  Site = dom(functor)
  return Sheaf(Site(), functor, X)
end


function makesheaf(functor::Functor, X::Data, cospans::AbstractArray{Multicospan{Ob,Hom,K}}) where {Data<:ACSet,Ob,Hom,K} 
  foreach(enumerate(cospans)) do (t, cospan)
    # add apex
    _apex = add_part!(X, :V, vlabel = apex(span), vidx = Interval(t, t+1)) 
    # add feet
    _vs = map(enumerate(feet(cospan))) do (k, foot)
      add_part!(X, :V, vlabel = foot, vtime = Interval(t+k-1))
    end
    # TODO this adds a redundant vertex
    # add legs
    foreach(enumerate(legs(cospan))) do (k, leg)
      add_part!(X, :E, eidx = SIE(Interval(t+k-1), Interval(t, t+1)), src = _apex, tgt = vs[k])
    end
  end
  Site = dom(functor)
  return Sheaf(Site(), functor, X)
end

# make the sheaf
_sheaf = makesheaf(FMySheaf(), acset(FMySheaf())(), _spans);
# TODO challenged here as acset function is defined in TemporalData.Narratives.SheafSite, whereas I am calling it in Main. Hygienic issue.

# as a sanity check, let's verify that we can get the vlabel at time = Interval(1,2)
getindex.(Ref(_data.subparts.vlabel), incident(_data, Interval(1,2), :vtime))
# ...and the elabel at inclusion Interval(1,1) --> Interval(1,2)
getindex.(Ref(_data.subparts.elabel), incident(_data, SIE(Interval(1), Interval(1,2)), :etime))

# TODO erroneously assuming ob(sheaf) = underlying category
function get(X::Sheaf, val)
  query = @match val begin
    val && if val isa ob(X) end => getindex.(Ref(data(X).subparts.vlabel), incident(data(X), val, :vidx))
    val && if val isa hom(X) end => getindex.(Ref(data(X).subparts.elabel), incident(data(X), val, :eidx))
    val && if val isa ob(codom(functor(X))) end => getindex.(Ref(data(X).subparts.vidx), incident(data(X), val, :vlabel)) 
    _ => nothing
  end
  @match query begin
    query && if isnothing(query) end => query
    query && if !isempty(query) end => Some(query)
    _ => nothing
  end
end

_i1=SIE(Interval(1), Interval(1,2));
_i2=SIE(Interval(2), Interval(1,2));
Cospan(_i1,_i2);

# does not yet exist
_i3=SIE(Interval(1), Interval(1,3));

# retrieve the 
get(_sheaf, _i1)
get(_sheaf, _i2)

# this should return nothing
get(_sheaf, Interval(1,3)) 
# this should return a new value
compute!(_sheaf, Interval(1,3))

# 
@data Shapes begin
  ShapeSpan(x)
  ShapeCospan(x)
end

function get(X::Sheaf, s::ShapeSpan) end

# get cospan at some element
function get(X::Sheaf, c::ShapeCospan)
  # get apex
  # apex = @match c begin
  #   ShapeCospan(x) => @match get.(Ref(X), x) begin
  #     # get edges into apex
  #     Some(xs) => @match incident.(Ref(data(X)), xs, :tgt) begin
  #       result && if !isempty(result) end => getindex(Ref(_sheaf.data.subparts.vlabel), result)
  #       _ => nothing
  #     end
  #     _ => nothing
  #   end
  #   _ => nothing
  # end
  # get apex
  _apex = @match c begin
    ShapeCospan(x) => get(X, x)
    _ => nothing
  end
  @info _apex
  # get legs into apex
  _legs = @match get.(Ref(X), apex) begin
    Some(xs) => xs
    _ => nothing
  end
  # get feet
  @info feet
end

# getindex(sheaf, a:b) = get(sheaf, Interval(a,b))
# getindex(sheaf, i:j, a:b) = get(sheaf, SIE(Interval(i,j), Interval(a,b)))
function compute!(X::Sheaf, idx)
  @match get(X, idx) begin
    Some(x) => x
    Nothing => nothing
  end
end

# function compute!(X::Sheaf, 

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

# given a cospan C = a --> c <-- b,
# extract the shape * --> * <-- *
#   (a -> (b,c) -> (f,g) -> C)
#   1. get(X, apex(C))
#   2. get.(Ref(X), feet(C))
#   3. get.(Ref(X), legs(C))
# diagram can be an anonymous function whose signature matches shape(J)

