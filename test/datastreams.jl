using ACSets, ACSets.ADTs
using Catlab
using TemporalData

X = Sheaf(DiscreteTime(), Graph);

x = @acset Graph begin
    V=2
    E=3
    src=[1,1,1]
    tgt=[2,1,1]
end;
f,_=homomorphisms(x,x);

stream=ACSetSpecStream(:A,
    [Add(Statement(:V, [Value(x)]), 1)
    ,Add(Statement(:V, [Value(x)]), 2)
    ,Add(Statement(:V, [Value(x)]), 3)
    ,Add(Statement(:V, [Value(x)]), [1,2])
    ,Add(Statement(:V, [Value(x)]), [2,3])
    ,Add(Statement(:E, [Value(f)]), 1 → [1,2])
    ,Add(Statement(:E, [Value(f)]), 2 → [1,2])
    ,Add(Statement(:E, [Value(f)]), 2 → [2,3])
    ,Add(Statement(:E, [Value(f)]), 3 → [2,3])
    ,Add(Statement(:V, [Value(x)]), [1,3]) # will missing data be computed?
   ]);


ingest!(X, stream)
