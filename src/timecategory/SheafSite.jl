module SheafSite

# The Sheaf knows about the Functor, and the functor knows about the Category.

equalizer(d::ParallelPair{Interval{T}, Interval{T}, SIE{T}}) where {T<:Number} = dom(d)

struct SheafUponSite{S<:Site, F<:Functor} <: AbstractSheaf
  site::S
  functor::F
  function SheafOnSite(site::S, functor::F) where {S,F}
    category(site) != dom(functor) || error("Underlying category of site $S disagrees with the domain of $F")
    new{S, F}(site, functor)
  end
end

# accessors
site(X::SheafUponSite) = X.site
functor(X::SheafUponSite) = X.functor
coverage(X::SheafUponSite) = coverage(site(X))

# ## Section

## TODO abstract section is not exported in jpf/sheaves
struct SiteSection{X<:SheafUponSite,D,V} <: AbstractSection
  sheaf::X
  domain::D
  value::V
end

# accessors
sheaf(s::SiteSection) = s.sheaf
functor(s::SiteSection) = functor(sheaf(s))
domain(s::SiteSection) = s.domain
value(s::SiteSection) = s.value

"""
Restriction on two sets of Strict Interval Embeddings 
"""
function restrict(U::Vector{SIE{T}}, V::Vector{SIE{T}}) where {T<:Number}
	V ⊆ U ? filter(f -> dom(f) ∈ map(dom, U), V) : error("AAA!!!")
end

"""
"""
function restrict(s::SiteSection, f::Hom) where Hom
	SiteSection(sheaf(s), domain(s), do_hom_map(functor(s), f)(value(s)))
end

function extend(cover::AbstractCover, sections::SiteSection) end

## TEST
module SheafTest
_p1 = SIE(Interval(1,1), Interval(1,20))
_p2 = SIE(Interval(1,1), Interval(1,20))
_PP = ParallelPair(_p1, _p2)
equalizer(_PP)

_q1 = SIE(Interval(1,5), Interval(1,20))
_q2 = SIE(Interval(1,5), Interval(1,20))
_QQ = ParallelPair(_q1, _q2)
equalizer(_QQ)
## END TEST
end


## TEST
Sec1 = SiteSection(Sh1, D, T) 
## END TEST





end
