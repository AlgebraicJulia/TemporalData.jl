module IntervalSite

export @site, issite, category, Cover, covers, ob, hom, DiscreteTime, ContinuousTime, JohnstoneCoverage, JohnstoneCover, AbstractCover, PartitionCover, site, refine, apex, cuts, limit, (→)

using Catlab
import Catlab: functor
import Catlab.CategoricalAlgebra.Categories: CatSize
import Catlab.Theories: dom, codom, id, ob, hom
import Catlab.CategoricalAlgebra: legs, apex, feet, colimit, limit

using MLStyle
using MLStyle.Modules.AST
using MLStyle.Modules.Cond
import Base: (≤)

using Reexport

include("IntervalCategory.jl")

@reexport using .IntervalCategory

issite(::C) where {C<:Cat} = false

abstract type AbstractCover{S} end

function is_type_parameterized(cat)
    @match cat begin
        ::UnionAll => !isnothing(cat.var)
        ::DataType => !isempty(cat.parameters)
        _ => false
    end
end

function getcategory(cat::Symbol, params::AbstractArray, __module__=@__MODULE__)
    if isdefined(__module__, cat)
        category = getfield(__module__, cat)
        is_type_parameterized(category) ? category{getfield.(Ref(__module__), params)...} : category
    else
        cat
    end
end

function site_impl(head, body, __module__)
    # parse head
    (site, (cat, params)) = @matchast head quote
        $S <: $C{$(T...)} => (S, (C, T))
        $S <: $C => (S, (C, []))
        $S => (S, (nothing, []))
    end
  
    # does site exist?
    (category, is_create) = @cond begin
        isdefined(__module__, site) => (getcategory(site, params,  __module__), false);
        isdefined(__module__, cat) => (getcategory(cat, params, __module__), true);
    end
    Ob, Hom = ob(category), hom(category)
    # TODO replace with catdata
    
    # substitute instances of Ob, Hom, Cov, and S in the block
    sub = @λ begin
        s :: Symbol -> @match s begin
            :Ob => Ob
            :Hom => Hom
            :Cov => Expr(:curly, :Cover, site)
            :S => site
            a => a
        end
        # TODO this does not need another match stmt
        e :: Expr -> @match e begin
            Expr(:call, :Cover, args...) => Expr(:call, :Cover, site, sub.(args)...)
            e => Expr(e.head, sub.(e.args)...)
        end
        e :: LineNumberNode -> nothing
        a -> a
    end
    defs = sub(body)
  
    # construct result block 
    result = quote end
    if is_create
        push!(result.args, quote
            struct $site <: $category end
            issite(::$(site)) = true
            category(::$(site)) = $category
  
            ob(::$(site)) = ob(category($site()))
            ob(::Type{$(site)}) = ob(category($site()))
            hom(::$(site)) = hom(category($site()))
            hom(::Type{$(site)}) = hom(category($site()))
        end)
    end
    push!(result.args, quote $defs end)
    #
    return result
end

"""    @site

Mathematically, a site is a category equipped with a coverage. In practice, since we already working in a category, defining a site is essentially the act of defining a coverage. For our purposes, rather than define a coverage function explicitly, we leave its existence implicit.

To implement a site, you need to define 
    
  1) `cover`, a constructor for `Cover` which dispatches over the site
  2) `refine`, a function which satisfies the refinement axiom.
  3) `iscovering`. a predicate which verifies that the cover satisfies the conditions of the cover.

A site over a category can be instantiated this way:
```
    @site MySite <: MyCategory
```
however at any time you may define functions for MySite by defining them in the @site block, like so:
```
    @site MySite begin
      cover(U::Cov) = ...
      refine(U::Cov, f::Hom) = ...
    end
```
@site will perform the following code substitutions
```
    Ob => object type of MyCat
    Hom => morphism type of MyCat
    Cov => Cover{MySite}
    S => MySite
```
as well as yield
```
    issite(::MySite) = true
    category(::MySite) = MyCategory
```
"""
macro site(head, body)
    site_impl(head, body, __module__) |> esc
end

macro site(head)
    site_impl(head, quote end, __module__) |> esc
end
  

# error handling
struct ExceptionObjectCategoryTypeMismatch <: Exception
    T::DataType
    C::DataType
end

function Base.showerror(io::IO, e::ExceptionObjectCategoryTypeMismatch)
    print(io, "type $T disagrees with object type for $C")
end

# ## COVERS

# accessors
site(U::AbstractCover{S}) where S = S
category(U::AbstractCover{S}) where S = category(S)

""" Every cover is a cospan satisfying a "covering" condition defined by the coverage (i.e., the site) """
struct Cover{S} <: AbstractCover{S}
    cospan::Multicospan
    #
    function Cover(::S, cospan::Multicospan) where S
        apex(cospan) isa ob(S) || error("$apex is not an object of the site $S")
        feet(cospan) isa AbstractVector{ob(S)} || error("$(typeof(feet)) are not object of the site $C")
        #
        new{S}(cospan)
    end
    function Cover(::S, objects::AbstractVector) where S
        new{S}(Cospan(objects...))
    end
    function Cover(::S, objects...) where S
        new{S}(Cospan(objects...))
    end
    # TODO this returns type Cover{DataType}
end
# TODO what is a trivial cover in a site?

# accessors
apex(U::Cover{S}) where S = apex(U.cospan)
legs(U::Cover{S}) where S = legs(U.cospan)
feet(U::Cover{S}) where S = dom.(legs(U))

# diagram methods
limit(U::Cover{S}) where S = limit(legs(U))

# display
Base.show(io::IO, cover::Cover{S}) where S = print(io, "$(apex(cover)) $(legs(cover))")

""" Implement this to check if a covering in a site is valid """
function covers(U::AbstractCover{S}) where S end

""" in a given site, applies its morphism to any two given covers """
path(V::Cover{S}, U::Cover{S}) where S = homs(S)(apex(V), apex(U))

"""
"If {fᵢ:cᵢ→ c}ᵢ is a covering family and g:b→c, then there exists a covering family {hⱼ:bⱼ→b}ⱼ such that each composite g∘hⱼ factors through some fᵢ"

Sheaf Theory through Examples, Rosiak (p. 316)

Implement this method in order to produce refinements of covers in your site.
"""
refine(U::AbstractCover{S}, V::AbstractCover{S}) where S = U

""" Implement this to check if one cover refines the other """
function isrefinementof(V::AbstractCover{S}, U::AbstractCover{S}) where S end

(≤)(V::Cover{S}, U::Cover{S}) where S = isrefinementof(V, U)

###

""" 
The opens of a JohnstoneCover are two partitions given by a single "cut," or some number within the apex. Because refinement of JohnstoneCovers along one of its opens is equivalent to subdividing the open, we store an arbitrary number of opens. Furthermore, since we do not care about the "shape" of the cover, we store this list of opens flatly ignoring the tree structure.
"""
struct PartitionCover{S,T,E} <: AbstractCover{S}
  apex::T
  cuts::Vector{E}
  #
  function PartitionCover(::S, apex::T, cuts::Vector{E}) where {E,T,S<:Cat}
    apex isa ob(S) || error("$apex is not an object of the site $S")
    E <: Union{ob(S).parameters...} || error("$E is not a parameter of $(category(S))")
    cuts ⊆ apex || error("$cuts are not contained within $apex")
    # TODO do we ignore cuts in the apex?
    new{S,T,E}(apex, sort(unique(cuts)))
  end
end

# accessors
apex(U::PartitionCover{S,T,E}) where {E,T,S} = U.apex
cuts(U::PartitionCover{S,T,E}) where {E,T,S} = U.cuts

# for redundancy
feet(U::PartitionCover{S,T,E}) where {E,T,S} = U.cuts

# display methods
Base.show(io::IO, U::PartitionCover{S,T,E}) where {E,T,S} = U

# methods
covers(U::PartitionCover{S,T,E}) where {E,T,S} = minimum(cuts(U)) ≤ bot(apex(U)) && maximum(cuts(U)) ≥ top(apex(U))

(→)(V::PartitionCover{S,T,E}, U::PartitionCover{S,T,E}) where {E,T,S} = apex(V) ⊆ apex(U)

function isrefinementof(V::A, U::A) where {E,T,S,A<:PartitionCover{S,T,E}}
  (V → U) && (cuts(U) == cuts(V)) || !any(cut -> bot(apex(V)) < cut < top(apex(V)), cuts(U))
end

## REFINEMENT ON JOHNSTONE SITE
###############################

#""" does the apex of a cover admit a map into the apex of the other """
#(→)(V::Cover{S}, U::Cover{S}) where {C,S<:Site{C}} = apex(V) ⊆ apex(U)

#""" checks that every foot of V is included into a foot of U """
#function isrefinementof(V::Cover{S}, U::Cover{S}) where {C,S<:JohnstoneCoverage{C}}
#  (V → U) && any(v -> any(u -> v ⊆ u, feet(U)), feet(V)) 
#end

#"""   refine(U::Cover{S}, f::Hom) where {H,C,S<:JohnstoneCoverage{C}} 

#Refines a Cover over U along a morphism g: V → U by a component-wise pullback of U. Returns a new Cover over V.
#"""
#function refine(U::Cover{S}, g::Hom) where {Hom,C,S<:JohnstoneCoverage{C}}
#  # f isa homs(S) || throw(ExceptionHomNotInSite{Hom, S}(f, S))
#  codom(g) == apex(U) || throw(ExceptionCodomApex{Hom, S}(S, g, U))
 
#  # TODO this breaks generality by assuming discrete time, SIE morphism
#  out = SIE.(convert(Vector{Interval{Int}}, filter(!isnothing, pullback.(legs(U), Ref(g)))), Ref(dom(g)))
#  @match out begin
#    [x] && if length(out) == 1 end => Cover(S(), SIE.(trivial_cut(dom(x)), Ref(dom(g))))
#    _ => Cover(S(), out)
#  end
#end

#""" refine(U::Cover{S}, V::Cover{S}) where {C,S<:JohnstoneCoverage{C}}

#Example:
# - covering family: f₁: [1,3] --> [1,7] <-- [3,6] :f₂\n
# - arbitrary map with same codomain g: [5,7] -> [1,7]\n
# - covering family h₁: [5,6] --> [5,7] <-- [6,7] :h₂

#"""
#function refine(U::Cover{S}, V::Cover{S}) where {C, S<:JohnstoneCoverage{C}}
#  V ≤ U || error("$V is not a refinement of $U")
#  out = map(legs(U)) do f
#    SIE(pullback(f, g), codom(f))
#  end
#  Cover(S(), Cospan(out...))
#end
# TODO need to 
#   1) fill in missing opens
#   2) fix error in homs. pertaining to generic versus parametric def of cat

## ALGORITHMS

# function check_refinement_axiom(coverings::Vector{Cover{S}}) where S
#   cfs = coveringfamilies
#   cond(k::Interval) = cfs[top(k)] ≤ cfs[bot(k)]
#   # # XXX unhappy with while loop
#   n = length(cfs)
#   out=let idx=1, count=0, J=jsl(n), refines=[]
#     while count ≤ n && idx ≤ n 
#       if cond(J[idx])
#         push!(refines, (J[idx], true))
#         count += 1
#       else
#         push!(refines, (J[idx], false))
#       end
#       idx += 1
#     end
#   refines
#   end
#   return out
# end

# exceptions
struct ExceptionJohnstoneCover <: Exception end
Base.showerror(io::IO, e::ExceptionJohnstoneCover) = print(io, "Covering family does not agree on codomain.")

struct ExceptionHomNotInSite{Hom,S} <: Exception 
  g::Hom
  site::S
end
Base.showerror(io::IO, e::ExceptionHomNotInSite) = print(io, "$g is not a morphism in $S")

struct ExceptionCodomApex{Hom,S} <: Exception 
  g::Hom
  U::Cover{S}
end
Base.showerror(io::IO, e::ExceptionCodomApex) = print(io, "Codomain of $g does not agree with apex of $U")

end
