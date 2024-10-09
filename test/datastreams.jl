using ACSets, ACSets.ADTs
using Catlab
using TemporalData

X = Sheaf(DiscreteTime(), Graph);

x = @acset Graph begin
    V=2; E=3
    src=[1,1,1]; tgt=[2,1,1]
end;
f,fs...=homomorphisms(x,x);

execute!(X, Add(Statement(:V, [Value(missing)])), 1)
execute!(X, Add(Statement(:V, [Value(x)])), 1)

insert!(X, Interval(1), x)
insert!(X, Interval(1,2), x)
insert!(X, SIE(Interval(1),Interval(1,2)), f)


# construct a stream of statements
stream=ACSetSpecStream(:A,
    [TimedStatement(Add(Statement(:V, [Value(x)])), 1),
     TimedStatement(Add(Statement(:V, [Value(x)])), 2)])

ingest!(X, stream)




execute!(X, Remove(Statement(:V, [Value(x)]), true), 1)
