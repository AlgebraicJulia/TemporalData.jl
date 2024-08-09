using Catlab

# other dependencies
using MLStyle, MLStyle.Modules.AST
using DataStructures

using ...IntervalSite
import ...IntervalSite: site

abstract type AbstractSection end
export AbstractSection

"""

A section is a sheaf-theoretical accessor
"""
struct Section{X<:AbstractSheaf, D, V} <: AbstractSection
  sheaf::X
  domain::D
  value::V
  function Section(sheaf::X, domain::D) where {X, D}
    values = getindex(sheaf, domain)
    new{X, D, typeof(values)}(sheaf, domain, values)
  end
end
export Section
# XXX This is duplicated from jpf/sheaves, but defined over our site-based sheaves

# accessors
sheaf(s::Section) = s.sheaf
domain(s::Section) = s.domain
value(s::Section) = s.value
functor(s::Section) = functor(sheaf(s))

export sheaf, domain, value, functor

# display
Base.show(io::IO, s::Section) = print(io, "$(value(s))\n  ⇑  \n$(domain(s))")

# for acset sheaves
# Section(X::ACSetSheaf, x) = 

# edges = incident(X, Interval(2), :vtime)

Base.getindex(sheaf::X, range::UnitRange{T}) where {X<:AbstractSheaf, T} = get(sheaf, Interval(range)) 

Base.getindex(sheaf::X, ob::Ob) where {X<:AbstractSheaf, Ob} = get(sheaf, ob)

function Base.getindex(sheaf::X, codom::UnitRange{T}, dom::UnitRange{T}) where {X<:AbstractSheaf, T}
  get(sheaf, StrictIntervalEmbedding(Interval(codom), Interval(dom)))
end

function getidx(X::Sheaf, f, val, attr)
  getindex.(Ref(f(X)), incident(data(X), val, attr))
end

# also what if the index is the same type as the ob
function get(X::Sheaf, val) where Sheaf <: AbstractSheaf
  @match val begin
    ::ob(X) => getidx(X, vlabel, val, :vidx) 
    ::hom(X) => getidx(X, elabel, val, :eidx)
    ::values(X).ob => getidx(X, vidx, val, :vlabel)
    ::values(X).hom => getidx(X, eidx, val, :elabel)
    _ => nothing
  end
end
export get

# return the multispan
function Base.get(X::Sheaf, span::Multispan{Ob,Hom,K}) where {Ob, Hom, K}
    # get index underlying legs
    left, right = get.(Ref(X), legs(span))
    left, right = @match (length(left), length(right)) begin
        (1, 1) => (left[1], right[1])
        (1, _) => (left[1], filter(i -> codom(i) == codom(left[1]), right)[1])
        (_, 1) => (filter(i -> codom(i) == codom(right[1]), left)[1], right[1]) 
        _ => error("need to flesh out more cases")
    end
    # If we knew X was contravariant, then we could dualize a priori
    Cospan(left, right)
    # if more than one set comes back, e.g.
    # [I(1) -> I(1,2)]
    # [I(2) -> I(1,2), I(2) -> I(2,3)]
end

# TODO this just relies on the apex
function Base.getindex(X::Sheaf, cospan::Multicospan{Ob,Hom,K}) where {Ob,Hom,K}
  apexids = incident(data(X), apex(cospan), :vidx)
  legs = getindex.(Ref(elabel(X)) 
                    ,incident(data(X), apexids, :tgt)[1])
  Cospan(legs...)
end
export getindex

function Base.getindex(X::Sheaf, span::Multispan{Ob,Hom,K}) where {Ob,Hom,K}
  apexids = incident(data(X), apex(span), :vidx)
  legs = getindex.(Ref(elabel(X)), incident(data(X), apexids, :tgt)[1])
  # Span(_legs...) 
  legs
end

# # TODO just use Cospan, no need for shapes
function getindex!(X::Sheaf, val::Cospan) where Sheaf <: AbstractSheaf
  # get id of apex
  apexids, the_apex = (incident(data(X), apex(val), :vidx), get(X, apex(val)))
  # get legs
  legids, legs = @match incident(data(dtg), apexids, :tgt) begin
      xs => (xs, getindex.(Ref(elabel(dtg)), xs[1]))
    _ => nothing
  end
  legs
  # Cospan(legs...)
end
export getindex!


# dom(X::DataSheaf{K,V,S}) where {K,V,S} = S
# codom(X::DataSheaf{K,V,S}) where {K,V,S} = V
# do_ob_map(X::DataSheaf{K,V,S}, U) where {K,V,S} = Section(X, U)
# do_hom_map(X::DataSheaf{K,V,S}, f::Hom) where {K,V,S} = Restriction() 

struct Restriction{X,D,V}
  src::Section{X,D,V}
  tgt::Section{X,D,V}
  function Restriction(src::Section{X,D,V}, tgt::Section{X,D,V}) where {X,D,V}
      new{X,D,V}(src, tgt)
  end
  function Restriction(sheaf::X, f::Hom) where {X<:AbstractSheaf,Hom}
    D, V = ob(sheaf), Graph 
    new{X,D,V}(Section{X,D,V}.(Ref(sheaf), [codom(f), dom(f)])...)
  end
end

"""    restrict(X::AbstractSheaf, s::Section, f::Hom) where Hom

If you supply a wrapped section, you should get a back a wrapped section.
"""
function restrict(s::Section, f::Hom) where Hom
  Section(sheaf(s), dom(f), do_hom_map(functor(s), f)(value(s)))
end

# TODO This is duplicated from jpf/sheaves
""" Infix operator for restrict """
(|)(s::Section, f::Hom) where Hom = restrict(s, f)

function extend(cover::AbstractCover, sections::Section) end

# error
struct ExceptionObjectNotInSite{T,S} <: Exception
  object::T
  site::S
end

Base.show(io::IO, e::ExceptionObjectNotInSite) = print(io, "$(e.object) is not in $(e.site)")

