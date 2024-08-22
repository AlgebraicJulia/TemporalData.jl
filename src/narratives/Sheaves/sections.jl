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
    domain::D # could be underlying diagram instead, i.e. *, * -> *, * -> * <- *
    value::V
    function Section(sheaf::X, domain::D, value::V) where {X,D,V}
        new{X, D, V}(sheaf, domain, value)
    end
    function Section(sheaf::X, domain::D) where {X, D}
        values = getindex(sheaf, domain)
        new{X, D, typeof(values)}(sheaf, domain, values)
    end
end
export Section
# XXX This is duplicated from jpf/sheaves, but defined over our site-based sheaves

function Section(sheaf::X, cospan::Multicospan) where {X<:AbstractSheaf}
    value = get(sheaf, cospan)
    Section(sheaf, cospan, value)
end

function Section(sheaf::X, span::Multispan) where {X<:AbstractSheaf}
    value = get(sheaf, span)
    Section(sheaf, span, value)
end

# accessors
sheaf(s::Section) = s.sheaf
domain(s::Section) = s.domain
value(s::Section) = s.value
functor(s::Section) = functor(sheaf(s))

export sheaf, domain, value, functor

# display
Base.show(io::IO, s::Section) = print(io, "$((value(s)))\n  ⇑  \n$(domain(s))")

function Base.getindex(sheaf::X, range::UnitRange{T}) where {X<:AbstractSheaf, T}
    get(sheaf, Interval(range))
end

Base.getindex(sheaf::X, ob::Ob) where {X<:AbstractSheaf, Ob} = get(sheaf, ob)

"""

"""
function Base.getindex(sheaf::X, codom::UnitRange{T}, dom::UnitRange{T}) where {X<:AbstractSheaf, T}
    get(sheaf, SIE(Interval(codom), Interval(dom)))
end

getidx(X::Sheaf, f, val, attr) = getindex.(Ref(f(X)), incident(data(X), val, attr))

"""
Given an index (or value) `x` of a sheaf `X`, get its corresponding values (or indices)
"""
function Base.get(X::Sheaf, x) where Sheaf <: AbstractSheaf
    @match x begin
        ::ob(X) => getidx(X, vlabel, x, :vidx) 
        ::hom(X) => getidx(X, elabel, x, :eidx)
        ::values(X).ob => getidx(X, vidx, x, :vlabel)
        ::values(X).hom => getidx(X, eidx, x, :elabel)
        _ => nothing
    end
end
    
    """
Given a span of indices (or values) `span` on a sheaf `X`, obtain the (co)span of values (or indices).
"""
function Base.get(X::Sheaf, span::Multispan{Ob,Hom,K}) where {Ob, Hom, K}
    left, right = get.(Ref(X), legs(span)) # get indices
    left, right = @match (length(left), length(right)) begin
        (1, 1) => (only(left), only(right))
        # for every match on the right leg, check that its codomain agrees with
        # that of the left match (they are touching the same apex)
        (1, _) => (only(left), 
                   only(filter(i -> codom(i) == codom(only(left)), right)))
        (_, 1) => (only(filter(i -> codom(i) == codom(only(right)), left)),
                   only(right)) 
        _ => error("need to flesh out more cases")
    end
    # If we knew X was contravariant, then we could dualize a priori
    Cospan(left, right)
end
# if more than one set comes back, e.g.
# [I(1) -> I(1,2)] , [I(2) -> I(1,2), I(2) -> I(2,3)]

# TODO this just relies on the apex
function Base.getindex(X::Sheaf, cospan::Multicospan{Ob,Hom,K}) where {Ob,Hom,K}
  apexids = incident(data(X), apex(cospan), :vidx)
  legs = getindex.(Ref(elabel(X)), incident(data(X), apexids, :tgt)[1])
  Cospan(legs...)
end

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

# TODO GENERALIZE FOR ARBITRARY DIAGRAMS

# RESTRICTION

struct Restriction{S<:AbstractSection,T<:AbstractSection} <: AbstractSection
  src::S
  tgt::T
  function Restriction(src::S, tgt::T) where {S<:AbstractSection,T<:AbstractSection}
      domain(tgt) → domain(src) || throw(RestrictionSectionError(src, tgt))
      new{S,T}(src, tgt)
  end
  function Restriction(sheaf::X, f::Hom) where {X<:AbstractSheaf,Hom}
    D, V = ob(sheaf), Graph 
    new{X,D,V}(Section{X,D,V}.(Ref(sheaf), [codom(f), dom(f)])...)
  end
end
export Restriction

struct RestrictionSectionError{S<:AbstractSection,T<:AbstractSection} <: Exception
    src::S
    tgt::T
end

Base.show_error(io::IO, e::RestrictionSectionError) =
    print(io, "There is not map from $(domain(tgt)) and $(domain(src))")

"""    restrict(X::AbstractSheaf, s::Section, f::Hom) where Hom

If you supply a wrapped section, you should get a back a wrapped section.
"""
function restrict(s::Section, f::Hom) where Hom
  Section(sheaf(s), dom(f), do_hom_map(functor(s), f)(value(s)))
end
export restrict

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

