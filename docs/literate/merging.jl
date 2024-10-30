using ACSets, ACSets.ADTs
using Catlab
import Catlab: graph
using TemporalData
using MLStyle

# Given a graph `g1`
g1 = @acset Graph begin
    V=3
    E=3
    src=[1,2,3]
    tgt=[2,3,1]
end
# and a subgraph we want to collapse
mergee = @acset Graph begin
    V=2
    E=1
    src=[1]
    tgt=[2]
end
# into
merged = @acset Graph begin
    V=1
    E=1
    src=[1]
    tgt=[1]
end
# ...we can obtain the bottom leg which gives us a new graph
g2 = @acset Graph begin
    V=2
    E=3
    src=[1,1,2]
    tgt=[1,2,1]
end

# the graph in the right leg has three edges, because we don't merge arrows going in opposite directions
span = merge(ACSetTransformation(mergee, g1, V=[1,2], E=[1]),
             ACSetTransformation(mergee, merged, V=[1,1], E=[1]))


X = Sheaf(DiscreteTime(), Graph)
i1, i2, i12 = Interval(1), Interval(2), Interval(1,2)
cospan = Cospan(SIE(i1, i12), SIE(i2, i12))

add!(X, cospan, span)
