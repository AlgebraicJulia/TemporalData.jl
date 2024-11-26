module DataGraphs

export ∩, second, intersect, randomgraphs, get_edges, compare_graphs, recover_graph, makerandomgraphs

# AlgebraicJulia dependencies
using ACSets
using Catlab
using ..DataConsumption

# other dependencies
using Random

import Base: ∩, intersect, merge

# TODO needs to be dynamized
function to_identity(g::T) where T<:ACSet
    ACSetTransformation(g,g,V=1:g.parts.V.val,E=1:g.parts.E.val)
end

function merge(inclusion::ACSetTransformation, mergemap::ACSetTransformation)
    d=pushout(mergemap, inclusion)
    bottomhom=d.cocone.legs[2]
    Span(to_identity(codom(inclusion)), bottomhom)
end

second(t::Tuple{T,T}) where T = t[2]

function intersect(gs::Vector{Graph})
  # get list of edges
  matching_edges = first.(filter(x->(==)(x...), collect(zip(get_edges.(gs)...))))
  vertices = (∪)(matching_edges...)
  @acset Graph begin
    V = length(vertices) 
    E = length(matching_edges)
    src = first.(matching_edges) .- (minimum(vertices) - 1)
    tgt = second.(matching_edges) .- (minimum(vertices) - 1)
  end
end

(∩)(g::Graph, h::Graph) = intersect([g,h])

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

""" Get edges from a graph"""
get_edges(graph::ACSet) = zip(graph[:, :src], graph[:, :tgt])

# TODO can be generalized for any ACSet
""" Get edges shared among a vector of graphs"""
compare_graphs(graphs::Vector{Graph}) = ∩(get_edges.(graphs)...)
compare_graphs(first::Graph, second::Graph) = compare_graphs([first, second])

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

function makerandomgraphs(N, V, E)
  Vs = 1:V; Es = [2:E...,1];
  map(PairIterator(randomgraphs(N, V, E))) do (g,h)
    # compare_graphs retrieves edges shared between two graphs
    # recover_graph builds a graph given a list of edges
    _G = recover_graph(compare_graphs(g,h); vsize=V, esize=E);
    
    Span(ACSetTransformation.(Ref((V=Vs, E=Es)), Ref(_G), [g,h])...)
  end
end

end
