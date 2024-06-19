# TODO ramsey
using Test
using Random

# DATA
square_0 = @acset Graph begin
  V = 4
  E = 4
  src = [1,2,3,4]
  tgt = [2,3,4,1]
end;
square_1 = @acset Graph begin
  V = 4
  E = 4
  src = [1,2,3,4]
  tgt = [3,1,4,2]
end;
square_2 = @acset Graph begin
  V = 4
  E = 4
  src = [1,2,3,4]
  tgt = [2,3,4,1]
end;
square_3 = @acset Graph begin
  V = 4
  E = 4
  src = [1,2,3,4]
  tgt = [3,1,4,2]
end;
square_4 = @acset Graph begin
  V = 4
  E = 4
  src = [1,2,3,4]
  tgt = [2,3,4,1]
end;
sqs = [square_0, square_1, square_2, square_3, square_4];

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

# morphisms=[ACSetTransformation((V=[1,2,3,4], E=[2,3,4,1]), square_1to2, square_1)
# ,ACSetTransformation((V=[1,2,3,4], E=[2,3,4,1]), square_1to2, square_2)
# ,ACSetTransformation((V=[1,2,3,4], E=[2,3,4,1]), square_2to3, square_3)
# ,ACSetTransformation((V=[1,2,3,4], E=[2,3,4,1]), square_2to3, square_4)]

# 
function randomgraphs(n::Int, V::Int, E::Int) 
  map(1:n) do x
    _x = rand(1:V, E)
    @acset Graph begin
      V = V
      E = E
      src = _x
      tgt = shuffle(_x) 
    end
  end
end
#
""" Get edges from a graph"""
get_edges(graph::ACSet) = zip(graph[:, :src], graph[:, :tgt])
# TODO can be generalized for any ACSet
""" Get edges shared among a vector of graphs"""
compare_graphs(graphs::Vector{Graph}) = ∩(get_edges.(graphs)...)
compare_graphs(first::Graph, second::Graph) = compare_graphs([first, second])
#
""" Reconstruct a graph from given set of shared edges """ 
function recover_graph(edges::Vector{Tuple{Int,Int}}; vsize=0, esize=0)
  if isempty(edges)
    return @acset Graph begin V = vsize; E = esize; src = 1:vsize; tgt = 1:vsize end
  end
  #S
  vsize = vsize == 0 ? max((edges...)...) : vsize # highest labeled vertex
  esize = esize == 0 ? (1:vsize) : esize
  src, tgt = [[x...] for x ∈ collect(zip(edges...))]
  @acset Graph begin 
    V = vsize
    E = esize
    src = src ∪ symdiff(1:vsize, src)
    tgt = tgt ∪ symdiff(1:vsize, tgt)
  end
end
 
# make random graphs
N, V, E = 4, 10, 10; Vs = 1:V; Es= [2:E..., 1];
out=map(PairIterator(randomgraphs(N, V, E))) do (g,h)
  _G = recover_graph(compare_graphs(g,h); vsize=V, esize=E);
  Span(ACSetTransformation.(Ref((V=Vs, E=Es)), Ref(_G), [g,h])...)
end;

# consider site
# consider data::Vector{J{T}} where J<:Diagram
# @sheaf site data
#   | verify that the diagram J obeys the coverage of the site
#   | verify that the T<:Ob

