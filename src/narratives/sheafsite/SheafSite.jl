module SheafSite

export AbstractSheaf, Sheaf, SchPresheaf, @sheaf, SmallCatSize, GraphCat, site, functor, data, coverage, ob, hom, dom, codom, getindex, acset

# AlgebraicJulia dependencies
using Catlab
import Catlab: functor
import Catlab.CategoricalAlgebra.Categories: CatSize
import Catlab.Theories: dom, codom, id, ob, hom
import Catlab.CategoricalAlgebra: legs, apex, feet, colimit, limit
using ACSets, ACSets.ADTs

# other dependencies
using MLStyle, MLStyle.Modules.AST, MLStyle.Modules.Cond
using DataStructures

using ...IntervalSite

import Base: ∈, *

(*)(x::Symbol, y::Symbol) = Symbol(string(x)*string(y))

struct SmallCatSize <: CatSize end

function acset end

# schema for presheaf
SchPresheaf = BasicSchema([:V, :E], [(:src,:E,:V),(:tgt,:E,:V)],
    [:VIdx, :EIdx, :VLabel, :ELabel],
    [(:vlabel, :V, :VLabel), (:vidx, :V, :VIdx)
     ,(:elabel, :E, :ELabel), (:eidx, :E, :EIdx)]);


abstract type AbstractSheaf end

# The Sheaf knows about the Functor, and the functor knows about the Category.
equalizer(d::ParallelPair{Interval{T}, Interval{T}, SIE{T}}) where {T<:Number} = dom(d)

""" This must be implemented for every functor """
iscontravariant(F::Functor) = false

# The site determines the category and the way the covers behave. If we have a
# bunch of time-varying data, it means we already have a sheaf, the sections of
# which are the data we have. 


# XXX this is duplicated from jpf/sheaves, but this is defined over sites rather than categories
""" A sheaf is a Set-valued functor on a site """
struct Sheaf{S,F,Data} <: AbstractSheaf
  site::S
  functor::F
  data::Data
  # function Sheaf(site::S, functor::F) where {S,F}
  #   validateSite(site, functor)   
  #   new{S,F}(site, functor)
  # end
  function Sheaf(site::S, functor::F, data::Data) where {S,F,Data}
    new{S,F,Data}(site, functor, data)
  end
  # function Sheaf(functor::Functor, X::Data, spans::Vector{Multispan{Ob,Hom,K}}) where {Data<:ACSet,Ob,Hom,K}
  #   foreach(enumerate(spans)) do (t, span)
  #     # add apex
  #     add_part!(X, :V, vlabel = apex(span), vidx = Interval(t, t+1))
  #     # add feet
  #     vs = map(enumerate(feet(span))) do (k, foot)
  #       add_part!(X, :V, vlabel = foot, vidx = Interval(t+k-1))
  #     end
  #     # add legs
  #     foreach(legs(span)) do leg
  #       add_part!(X, :E, elabel = leg, eidx = SIE(Interval(t), Interval(t,t+1)), src = vs[1], tgt = vs[2])
  #     end
  #   end
  #   @info functor
  #   Site = dom(functor)
  #   return new{Site,Functor,Data}(Site(), functor, X)
  # end
  # function Sheaf(functor::Functor, X::Data, cospans::Vector{Multicospan{Ob,Hom,K}}) where {Data<:ACSet,Ob,Hom,K} 
  #   foreach(enumerate(cospans)) do (t, cospan)
  #     # add apex
  #     add_part!(X, :V, vlabel = apex(span), vidx = Interval(t, t+1)) 
  #     # add feet
  #     vs = map(enumerate(feet(cospan))) do (k, foot)
  #       add_part!(X, :V, vlabel = foot, vtime = Interval(t+k-1))
  #     end
  #     # TODO this adds a redundant vertex
  #     # add legs
  #     foreach(legs(cospan)) do leg
  #       add_part!(X, :E, eidx = SIE(Interval(t), Interval(t, t+1)), src = vs[1], tgt = vs[2])
  #     end
  #   end
  #   @info functor
  #   Site = dom(functor)
  #   return new{Site,Functor,Data}(Site(), functor, X)
  # end
end
# fixed diagrams have converters to unfixed diagrams. call 
# FreeDiagram(Cospan/Span)
# TODO deduplicate vertices

# dot accessors
site(X::Sheaf{S,F,Data}) where {S,F,Data} = X.site
functor(X::Sheaf{S,F,Data}) where {S,F,Data} = X.functor
data(X::Sheaf{S,F,Data}) where {S,F,Data} = X.data

# composed accessors
coverage(X::Sheaf{S,F,Data}) where {S,F,Data} = coverage(site(X))
ob(X::Sheaf{S,F,Data}) where {S,F,Data} = ob(site(X))
hom(X::Sheaf{S,F,Data}) where {S,F,Data} = hom(site(X))
dom(X::Sheaf{S,F,Data}) where {S,F,Data} = dom(functor(X))
codom(X::Sheaf{S,F,Data}) where {S,F,Data} = codom(functor(X))

# display
function Base.show(io::IO, sheaf::Sheaf{S,F,Data}) where {S,F,Data}
  print(io, "Site: $(site(sheaf)), Functor: $(functor(sheaf))\n")
  pretty_tables(data(sheaf); autowrap = true, columns_width = 30, linebreaks = true, show_row_number = false)
end

# SHEAF MACRO

macro sheaf(head,body)
  sheaf_impl(head,body,__module__) |> esc
end

# Consider the site to be "stuff" with "information" (coverage).
# @sheaf MySheaf : Concrete → Abstraction ("...in terms of...")
function sheaf_impl(head,body,__module__) 
  # parse
  (sheafname, sitename, targetname) = @matchast head quote
      $sheaf : $site → $target => (sheaf, site, target)
      $sheaf : $site --> $target => (sheaf, site, target)
    _ => nothing
  end
  
  # validate
  (sheaf, create_sheaf) = needtomake(sheafname, __module__)
  (site, create_site) = needtomake(sitename, __module__)
  (target, create_target) = needtomake(targetname, __module__)

  # substitute

  # construct
  result = quote end

  # check if the target is a (co)presheaf or a category
  # this is for the benefit of
  #   1) the functor implementation
  #   2) the ACSet Sheaf
  targetcatname = target isa Symbol ? target * :Cat : targetname * :Cat
  @cond begin
    create_target => push!(result.args, quote end)
    !(target <: Category) => push!(result.args, quote
      struct $targetcatname <: Category{$target, ACSetTransformation, SmallCatSize} end
      ob(::$(targetcatname)) = $target
      hom(::$(targetcatname)) = ACSetTransformation
    end)
    # other case when target is a category already
  end
  
  # this could be broken into small functions which push to result
  # TODO I am displeased by the symbol munging
  if create_sheaf
    functor = :F * sheafname
    acsettype = :PSh * sheafname
    acsetname = sitename * targetname
    stmt = quote
      
      # sheaf as empty struct
      # Sheaf(::$functor, data) = Sheaf(site($functor())(), $functor(), data)
      
      # sheaf as functor struct
      struct $functor <: Functor{$site, $targetcatname} end
      dom(::$(functor)) = $site
      codom(::$(functor)) = $target
      do_ob_map(::$(functor), x::$(ob(site))) = x
      do_hom_map(::$(functor), f::$(hom(site))) = f
      
      site(::$(functor)) = dom($(functor)())
      site($(functor)) = dom($(functor))
      # sheaf as instance of ThPresheaf: TODO
     
      # sheaf as ACSet (as data)
      @ACSets.acset_type $acsettype(SchPresheaf, index=[:src,:tgt])
      $acsetname = $acsettype{$(catdata(site))..., $target, ACSetTransformation}

      # retrieving the acset
      acset(::$functor) = $acsetname
      acset($(functor)) = $acsetname

      # using the coverage type, build a constructor
      
      # accessing data in a sheaf
      function Section(::$functor, x) end
    end
    push!(result.args, stmt)
  end

  return result
end

Base.getindex(X::Sheaf, range::UnitRange{T}) where T = get(X, Interval(range)) 
Base.getindex(X::Sheaf, codom::UnitRange{T}, dom::UnitRange{T}) where T = get(X, SIE(Interval(codom), Interval(dom)))

function validateSite(site::S, functor::F) where {S,F}
  category(site) == dom(functor) || throw(ExceptionFunctorSheafMismatch(site, functor))
  iscontravariant(functor) || throw(ExceptionFunctorContravariance(functor))
end

# TODO upstream
catdata(C::Cat) where {Cat<:Category} = (ob(C), hom(C))
catdata(C::DataType) = C <: Category ? catdata(C()) : error("$C is not a category")

# TODO use in sites
needtomake(x::Symbol, __module__=@__MODULE__) = @cond begin
  isdefined(__module__, x) => (getfield(__module__, x), false);
  _ => (x, true);
end

function makecat(name::Symbol, ob::Symbol, hom::Symbol, __module__=@__MODULE__)
  ob, hom = getfield.(__module__, [ob, hom])
  quote struct $name <: Category{$ob, $hom, SmallCatSize} end end
end

# TODO annotate types
function makecat(name::Symbol, ob, hom)
  quote struct $name <: Category{$ob, $hom, SmallCatSize} end end
end

function acsettocat(acsetsymbol::Symbol, __module__=@__MODULE__)
  getfield(__module__, acsetsymbol) <: ACSet || error("not an ACSet type")
  makecat(acsetsymbol * :Cat, acsetsymbol, ACSetTransformation)
end

struct ExceptionFunctorSheafMismatch{S<:Category{T where T}} <: Exception
  site::S
  functor::Functor
end

Base.showerror(io::IO, e::ExceptionFunctorSheafMismatch) = 
print(io, "Underlying category of site $(e.site) disagrees with the domain of $(e.functor)")

struct ExceptionFunctorCovariance <: Exception
  functor::Functor
end
Base.showerror(io::IO, e::ExceptionFunctorCovariance) = 
print(io, "Functor $(e.functor) needs to be covariant")

struct ExceptionFunctorContravariance <: Exception
  functor::Functor
end
Base.showerror(io::IO, e::ExceptionFunctorContravariance) = 
print(io, "Functor $(e.functor) needs to be contravariant")

# struct FData <: Functor{C<:Cat,FinSets} end
# dom(::FData) = C
# codom(::FData) = FinSets
# do_ob_map(::FData, x) = x
# do_hom_map(::FData, f) = f

# struct FConstant <: Functor{C<:Cat, D<:Cat} end
# dom(::FConstant) = C
# codom(::FConstant) = D
# do_ob_map(::FConstant, x) = x
# do_hom_map(::FConstant, f) = id(x)

# struct ConstantSheaf{S,F<:Functor} <: AbstractSheaf
#   site::S,
#   functor::F
#   struct ConstantSheaf(site, F::Functor) end
# end

# struct Cosheaf{S<:AbstractSite, F<:Functor} <: AbstractSheaf
#   site::S
#   functor::F
#   function Cosheaf(site::S, functor::F) where {S,F}
#     category(site) == dom(functor) || throw(ExceptionFunctorSheafMismatch(site, functor))
#     iscontravariant(functor) == false || throw(ExceptionFunctorCovariant(functor))
#     new{S,F}(site, functor)
#   end
# end

end
