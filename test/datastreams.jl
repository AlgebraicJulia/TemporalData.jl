using ACSets, ACSets.ADTs
using Catlab
using TemporalData

X = Sheaf(DiscreteTime(), Graph);

x = @acset Graph begin
    V=2; E=3
    src=[1,1,1]; tgt=[2,1,1]
end;
f,fs...=homomorphisms(x,x);

execute!(X, Add(Statement(:V, [Value(missing)])), Interval(1))
execute!(X, Add(Statement(:V, [Value(x)])), Interval(1))

add!(X, Interval(1), x)
add!(X, Interval(1,2), x)
add!(X, SIE(Interval(1),Interval(1,2)), f)

# construct a stream of statements
stream=ACSetSpecStream(:A, 
    [TimedStatement(Add(Statement(:V, [Value(x)])), 
        Interval(1)),
     TimedStatement(Add(Statement(:V, [Value(x)])), 
        Interval(2)),
     TimedStatement(Add(Statement(:V, [Value(x)])),
        Interval(1,2)),
     TimedStatement(Add(Statement(:E, [Value(f)])), 
        SIE(Interval(1), Interval(1,2))),
    TimedStatement(Add(Statement(:E, [Value(f)])), 
        SIE(Interval(2), Interval(1,2))) 
    ])

using Random
Random.shuffle!(stream::ACSetSpecStream) = shuffle!(stream.body)


shuffle!(stream)

ingest!(X, stream)

remove!(X, Interval(1))


shuffle!(stream)

execute!(X, Remove(Statement(:V, [Value(x)]), true), 1)
