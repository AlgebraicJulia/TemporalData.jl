# This file defines Section and Restriction constructors.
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
        values = get(sheaf, domain)
        new{X, D, typeof(values)}(sheaf, domain, values)
    end
end
export Section
# XXX This is duplicated from jpf/sheaves, but defined over our site-based sheaves

# TODO this should be like a view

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
function Base.show(io::IO, s::Section)
    print(io, "$((value(s)))\n  ⇑  \n$(typeof(domain(s)))")
end

getidx(X::Sheaf, f, val, attr) = getindex.(Ref(f(X)), incident(data(X), val, attr))

# TODO GENERALIZE FOR ARBITRARY DIAGRAMS

# RESTRICTION

"""
Restrictions are morphisms among sections of sheaves
"""
struct Restriction{S<:AbstractSection,T<:AbstractSection}
    src::S
    tgt::T
    # if U -> V, then F(V) -> F(U)
    # function Restriction(src::FV, tgt::FU) where {FU<:AbstractSection,FV<:AbstractSection}
    #     @match (domain(src), domain(tgt)) begin

    #     # domain(tgt) → domain(src) || throw(RestrictionSectionError(src, tgt))
    #     new{FV, FU}(src, tgt)
    # end
    # function Restriction(sheaf::X, f::Hom) where {X<:AbstractSheaf,Hom}
    #     D = ob(sheaf); V = Graph
    #     new(Section.(Ref(sheaf), [codom(f), dom(f)])...)
    # end
end
export Restriction

struct RestrictionSectionError{S<:AbstractSection,T<:AbstractSection} <: Exception
    src::S
    tgt::T
end

# Base.show_error(io::IO, e::RestrictionSectionError) =
#     print(io, "There is not map from $(domain(tgt)) and $(domain(src))")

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

Base.showerror(io::IO, e::ExceptionObjectNotInSite) = print(io, "$(e.object) is not in $(e.site)")



