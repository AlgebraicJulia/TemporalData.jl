module SheafSite

export AbstractSheaf, Sheaf, SchPresheaf, @sheaf, SmallCatSize, GraphCat, site, functor, data, coverage, ob, hom, dom, codom, getindex, acset, PresheafACSet, values, add_part!, add_data!

# AlgebraicJulia dependencies
using Catlab
import Catlab: functor
import Catlab.CategoricalAlgebra.Categories: CatSize
import Catlab.Theories: dom, codom, id, ob, hom
import Catlab.CategoricalAlgebra: legs, apex, feet, colimit, limit
using Catlab.Graphs.BasicGraphs: Graph

using ACSets, ACSets.ADTs
import ACSets: add_part!

# other dependencies
using MLStyle, MLStyle.Modules.AST, MLStyle.Modules.Cond
using DataStructures

using ...IntervalSite
import ...IntervalSite: site

import Base: ∈, *, get, getindex

struct SmallCatSize <: CatSize end

# schema for presheaf
SchPresheaf = BasicSchema([:V, :E], [(:src,:E,:V),(:tgt,:E,:V)],
    [:VIdx, :EIdx, :VLabel, :ELabel],
    [(:vlabel, :V, :VLabel), (:vidx, :V, :VIdx)
     ,(:elabel, :E, :ELabel), (:eidx, :E, :EIdx)]);

@acset_type PresheafACSet(SchPresheaf, index=[:src, :tgt])

abstract type AbstractSheaf end

mutable struct Sheaf{T,VIdx,EIdx,VLabel,ELabel} <: AbstractSheaf
  site::T
  data::PresheafACSet{VIdx,EIdx,VLabel,ELabel}
  #
  function Sheaf(site::T, ::Type{A}) where {T,A<:ACSet}
    data = PresheafACSet{ob(site), hom(site), A, ACSetTransformation}()
    new{T, ob(site), hom(site), A, ACSetTransformation}(site, data)
  end
end


# y = Sheaf(DiscreteTime(), PresheafACSet{Interval{Int}, SIE{Int}, Interval{Int}, SIE{Int}});

# accessors
site(X::Sheaf) = X.site
data(X::Sheaf) = X.data

# categorical accessors
ob(X::Sheaf) = ob(site(X))
hom(X::Sheaf) = hom(site(X))

# values
values(X::Sheaf{T, VIdx, EIdx, VLabel, ELabel}) where {T,VIdx,EIdx,VLabel,ELabel} = (ob=VLabel, hom=ELabel)

function acset(X::Sheaf{T,VIdx,EIdx,VLabel,ELabel}) where {T,VIdx,EIdx,VLabel,ELabel}
  PresheafACSet{VIdx, EIdx, VLabel, ELabel}
end

# # type accessors
parameters(X::Sheaf) = typeof(X).parameters

# display
function Base.show(io::IO, sheaf::Sheaf)
  print(io, "Sheaf over $(data(sheaf))")
  pretty_tables(data(sheaf); autowrap = false, columns_width = 20, linebreaks = false, show_row_number = false)
end

Base.getindex(sheaf::X, range::UnitRange{T}) where {X<:AbstractSheaf, T} = get(sheaf, Interval(range)) 

function Base.getindex(sheaf::X, codom::UnitRange{T}, dom::UnitRange{T}) where {X<:AbstractSheaf, T}
  get(sheaf, StrictIntervalEmbedding(Interval(codom), Interval(dom)))
end

add_part!(X::Sheaf, kw...) = add_part!(data(X), kw...)

function add_data!(X::Sheaf, spans::AbstractArray{Multispan{Ob,Hom,K}}) where {Ob,Hom,K}
  foreach(enumerate(spans)) do (t, span)
    # add apex
    _apex = add_part!(X, :V, vlabel = apex(span), vidx = Interval(t, t+1))
    # add feet
    _vs = map(enumerate(feet(span))) do (k, foot)
      add_part!(X, :V, vlabel = foot, vidx = Interval(t+k-1))
    end
    # add legs
    foreach(enumerate(legs(span))) do (k, leg)
      add_part!(X, :E, elabel = leg, eidx = SIE(Interval(t+k-1), Interval(t,t+1)), src = _vs[k], tgt = _apex)
    end
  end
end

@data Option begin
  Just(x)
  Nothing
end

# TODO move to Section
# also what if the index is the same type as the ob
function get(X::Sheaf, val) where Sheaf <: AbstractSheaf
  query = @match val begin
    val && if val isa ob(X) end => getindex.(Ref(data(X).subparts.vlabel), incident(data(X), val, :vidx))
    val && if val isa hom(X) end => getindex.(Ref(data(X).subparts.elabel), incident(data(X), val, :eidx))
    val && if val isa values(X).ob end => getindex.(Ref(data(X).subparts.vidx), incident(data(X), val, :vlabel))
    val && if val isa values(X).hom end => getindex.(Ref(data(X).subparts.eidx), incident(data(X), val, :elabel))
    _ => nothing
  end
  @match Just(query) begin
    Just(x) && if !isempty(x) end => Just(x)
    _ => nothing
  end
end

# TODO this just relies on the apex
function getindex(X::Sheaf, cospan::Multicospan{Ob,Hom,K}) where {Ob,Hom,K}
  _apexids = incident(data(X), apex(cospan), :vidx)
  _legs = getindex.(Ref(data(X).subparts.elabel) 
                    ,incident(data(X), _apexids, :tgt)[1])
  Cospan(_legs...)
end

function getindex(X::Sheaf, span::Multispan{Ob,Hom,K}) where {Ob,Hom,K}
  _apexids = incident(data(X), apex(span), :vidx)
  _legs = getindex.(Ref(data(X).subparts.elabel)
                    ,incident(data(X), _apexids, :tgt)[1])
  # Span(_legs...) 
  _legs
end


# @data Shapes begin
#   SSpan(x)
#   SCospan(x)
# end

# # TODO just use Cospan, no need for shapes
# function getindex!(X::Sheaf, val::SCospan) where Sheaf <: AbstractSheaf
#   # get id of apex
#   _apexids, _apex = @match val begin
#     SCospan(x) => (incident(data(X), apex(x), :vidx), get(X, apex(x)))
#     _ => nothing
#   end
#   # get legs
#   _legids, _legs = @match incident(data(dtg), _apexids, :tgt) begin
#       xs => (xs, getindex.(Ref(data(dtg).subparts.elabel), xs[1]))
#     _ => nothing
#   end
#   Cospan(_legs...)
# end



# The Sheaf knows about the Functor, and the functor knows about the Category.
equalizer(d::ParallelPair{Interval{T}, Interval{T}, SIE{T}}) where {T<:Number} = dom(d)

# """ This must be implemented for every functor """
# iscontravariant(F::Functor) = false

# The site determines the category and the way the covers behave. If we have a
# bunch of time-varying data, it means we already have a sheaf, the sections of
# which are the data we have. 

# SHEAF MACRO

macro sheaf(head,body)
  sheaf_impl(head,body,__module__) |> esc
end

#function sheaf_impl(head,body,__module__)
#  # parse
#  (sheafname, sitename, targetname) = @matchast head quote
#    $sheaf : $site → $target => (sheaf, site, target)
#    $sheaf : $site --> $target => (sheaf, site, target)
#    _ => nothing
#  end
  
#  # validate
#  (sheaf, create_sheaf) = needtomake(sheafname, __module__)
#  (site, create_site) = needtomake(sitename, __module__)
#  (target, create_target) = needtomake(targetname, __module__)

#  #
#  result = quote end

#  # make target
#  (obs, homs) = @match create_target begin
#    true && if target <: Category end => (ob(target), hom(target))
#    true && if target <: ACSet end => (getfield(__module__, target), ACSetTransformation)
#    false && if target <: ACSet end => (target, ACSetTransformation)
#    _ => error("ahh!!!")
#  end

#  # sheaf
#  @match create_sheaf begin
#    true => push!(result.args, quote
#        mutable struct $sheaf <: AbstractSheaf
#          data::PresheafACSet{$(catdata(site))..., $obs, $homs}
#        end

#        site($sheaf) = $site; site(::$sheaf) = $site
#        values(::$sheaf) = (obs=$obs, homs=$homs)
#    end)
#    _ => nothing
#  end

#  return result
#end

# XXX this is duplicated from jpf/sheaves, but this is defined over sites rather than categories
# """ A sheaf is a Set-valued functor on a site """
# struct Sheaf{S,F,Data} <: AbstractSheaf
#   site::S
#   functor::F
#   data::Data
#   # function Sheaf(site::S, functor::F) where {S,F}
#   #   validateSite(site, functor)   
#   #   new{S,F}(site, functor)
#   # end
#   function Sheaf(site::S, functor::F, data::Data) where {S,F,Data}
#     new{S,F,Data}(site, functor, data)
#   end
#   # function Sheaf(functor::Functor, X::Data, spans::Vector{Multispan{Ob,Hom,K}}) where {Data<:ACSet,Ob,Hom,K}
#   #   foreach(enumerate(spans)) do (t, span)
#   #     # add apex
#   #     add_part!(X, :V, vlabel = apex(span), vidx = Interval(t, t+1))
#   #     # add feet
#   #     vs = map(enumerate(feet(span))) do (k, foot)
#   #       add_part!(X, :V, vlabel = foot, vidx = Interval(t+k-1))
#   #     end
#   #     # add legs
#   #     foreach(legs(span)) do leg
#   #       add_part!(X, :E, elabel = leg, eidx = SIE(Interval(t), Interval(t,t+1)), src = vs[1], tgt = vs[2])
#   #     end
#   #   end
#   #   @info functor
#   #   Site = dom(functor)
#   #   return new{Site,Functor,Data}(Site(), functor, X)
#   # end
#   # function Sheaf(functor::Functor, X::Data, cospans::Vector{Multicospan{Ob,Hom,K}}) where {Data<:ACSet,Ob,Hom,K} 
#   #   foreach(enumerate(cospans)) do (t, cospan)
#   #     # add apex
#   #     add_part!(X, :V, vlabel = apex(span), vidx = Interval(t, t+1)) 
#   #     # add feet
#   #     vs = map(enumerate(feet(cospan))) do (k, foot)
#   #       add_part!(X, :V, vlabel = foot, vtime = Interval(t+k-1))
#   #     end
#   #     # TODO this adds a redundant vertex
#   #     # add legs
#   #     foreach(legs(cospan)) do leg
#   #       add_part!(X, :E, eidx = SIE(Interval(t), Interval(t, t+1)), src = vs[1], tgt = vs[2])
#   #     end
#   #   end
#   #   @info functor
#   #   Site = dom(functor)
#   #   return new{Site,Functor,Data}(Site(), functor, X)
#   # end
# end
# # fixed diagrams have converters to unfixed diagrams. call 
# # FreeDiagram(Cospan/Span)
# # TODO deduplicate vertices

# # dot accessors
# site(X::Sheaf{S,F,Data}) where {S,F,Data} = X.site
# functor(X::Sheaf{S,F,Data}) where {S,F,Data} = X.functor
# data(X::Sheaf{S,F,Data}) where {S,F,Data} = X.data

# # composed accessors
# coverage(X::Sheaf{S,F,Data}) where {S,F,Data} = coverage(site(X))
# ob(X::Sheaf{S,F,Data}) where {S,F,Data} = ob(site(X))
# hom(X::Sheaf{S,F,Data}) where {S,F,Data} = hom(site(X))
# dom(X::Sheaf{S,F,Data}) where {S,F,Data} = dom(functor(X))
# codom(X::Sheaf{S,F,Data}) where {S,F,Data} = codom(functor(X))




# function makesheaf(::Type{T}, spans::AbstractArray{Multispan{Ob,Hom,K}}) where {T<:AbstractSheaf,Ob,Hom,K}
#   X = acset(T)() 
#   foreach(enumerate(spans)) do (t, span)
#     # add apex
#     _apex = add_part!(X, :V, vlabel = apex(span), vidx = Interval(t, t+1))
#     # add feet
#     _vs = map(enumerate(feet(span))) do (k, foot)
#       add_part!(X, :V, vlabel = foot, vidx = Interval(t+k-1))
#     end
#     # add legs
#     foreach(enumerate(legs(span))) do (k, leg)
#       add_part!(X, :E, elabel = leg, eidx = SIE(Interval(t+k-1), Interval(t,t+1)), src = _vs[k], tgt = _apex)
#     end
#   end
#   return T(X)
# end

# function makesheaf(::Type{T}, cospans::AbstractArray{Multicospan{Ob,Hom,K}}) where {T<:AbstractSheaf,Ob,Hom,K} 
#   X = acset(T)()
#   foreach(enumerate(cospans)) do (t, cospan)
#     # add apex
#     _apex = add_part!(X, :V, vlabel = apex(span), vidx = Interval(t, t+1)) 
#     # add feet
#     _vs = map(enumerate(feet(cospan))) do (k, foot)
#       add_part!(X, :V, vlabel = foot, vtime = Interval(t+k-1))
#     end
#     # TODO this adds a redundant vertex
#     # add legs
#     foreach(enumerate(legs(cospan))) do (k, leg)
#       add_part!(X, :E, eidx = SIE(Interval(t+k-1), Interval(t, t+1)), src = _apex, tgt = vs[k])
#     end
#   end
#   return T(X)
# end

# # Consider the site to be "stuff" with "information" (coverage).
# # @sheaf MySheaf : Concrete → Abstraction ("...in terms of...")
# # function sheaf_impl(head,body,__module__) 
# #   # parse
# #   (sheafname, sitename, targetname) = @matchast head quote
# #       $sheaf : $site → $target => (sheaf, site, target)
# #       $sheaf : $site --> $target => (sheaf, site, target)
# #     _ => nothing
# #   end
  
# #   # validate
# #   (sheaf, create_sheaf) = needtomake(sheafname, __module__)
# #   (site, create_site) = needtomake(sitename, __module__)
# #   (target, create_target) = needtomake(targetname, __module__)

# #   # substitute

# #   # construct
# #   result = quote end

# #   # check if the target is a (co)presheaf or a category
# #   # this is for the benefit of
# #   #   1) the functor implementation
# #   #   2) the ACSet Sheaf
# #   targetcatname = target isa Symbol ? target * :Cat : targetname * :Cat
# #   @cond begin
# #     create_target => push!(result.args, quote end)
# #     !(target <: Category) => push!(result.args, quote
# #       struct $targetcatname <: Category{$target, ACSetTransformation, SmallCatSize} end
# #       ob(::$(targetcatname)) = $target
# #       hom(::$(targetcatname)) = ACSetTransformation
# #     end)
# #     # other case when target is a category already
# #   end
  
# #   # this could be broken into small functions which push to result
# #   # TODO I am displeased by the symbol munging
# #   if create_sheaf
# #     functor = :F * sheafname
# #     acsettype = :PSh * sheafname
# #     acsetname = sitename * targetname
# #     stmt = quote
      
# #       # sheaf as empty struct
# #       # Sheaf(::$functor, data) = Sheaf(site($functor())(), $functor(), data)
      
# #       # sheaf as functor struct
# #       struct $functor <: Functor{$site, $targetcatname} end
# #       dom(::$(functor)) = $site
# #       codom(::$(functor)) = $target
# #       do_ob_map(::$(functor), x::$(ob(site))) = x
# #       do_hom_map(::$(functor), f::$(hom(site))) = f
      
# #       site(::$(functor)) = dom($(functor)())
# #       site($(functor)) = dom($(functor))
# #       # sheaf as instance of ThPresheaf: TODO
     
# #       # sheaf as ACSet (as data)
# #       @ACSets.acset_type $acsettype(SchPresheaf, index=[:src,:tgt])
# #       $acsetname = $acsettype{$(catdata(site))..., $target, ACSetTransformation}

# #       # retrieving the acset
# #       acset(::$functor) = $acsetname
# #       acset($(functor)) = $acsetname

# #       # using the coverage type, build a constructor
      
# #       # accessing data in a sheaf
# #       function Section(::$functor, x) end
# #     end
# #     push!(result.args, stmt)
# #   end

# #   return result
# # end


# function validateSite(site::S, functor::F) where {S,F}
#   category(site) == dom(functor) || throw(ExceptionFunctorSheafMismatch(site, functor))
#   iscontravariant(functor) || throw(ExceptionFunctorContravariance(functor))
# end

# # TODO upstream
catdata(C::Cat) where {Cat<:Category} = (ob(C), hom(C))
catdata(C::DataType) = C <: Category ? catdata(C()) : error("$C is not a category")

# # TODO use in sites
needtomake(x::Symbol, __module__=@__MODULE__) = @cond begin
  isdefined(__module__, x) => (getfield(__module__, x), false);
  _ => (x, true);
end

# function makecat(name::Symbol, ob::Symbol, hom::Symbol, __module__=@__MODULE__)
#   ob, hom = getfield.(__module__, [ob, hom])
#   quote struct $name <: Category{$ob, $hom, SmallCatSize} end end
# end

# # TODO annotate types
# function makecat(name::Symbol, ob, hom)
#   quote struct $name <: Category{$ob, $hom, SmallCatSize} end end
# end

# function acsettocat(acsetsymbol::Symbol, __module__=@__MODULE__)
#   getfield(__module__, acsetsymbol) <: ACSet || error("not an ACSet type")
#   makecat(acsetsymbol * :Cat, acsetsymbol, ACSetTransformation)
# end

# struct ExceptionFunctorSheafMismatch{S<:Category{T where T}} <: Exception
#   site::S
#   functor::Functor
# end

# Base.showerror(io::IO, e::ExceptionFunctorSheafMismatch) = 
# print(io, "Underlying category of site $(e.site) disagrees with the domain of $(e.functor)")

# struct ExceptionFunctorCovariance <: Exception
#   functor::Functor
# end
# Base.showerror(io::IO, e::ExceptionFunctorCovariance) = 
# print(io, "Functor $(e.functor) needs to be covariant")

# struct ExceptionFunctorContravariance <: Exception
#   functor::Functor
# end
# Base.showerror(io::IO, e::ExceptionFunctorContravariance) = 
# print(io, "Functor $(e.functor) needs to be contravariant")

# # struct FData <: Functor{C<:Cat,FinSets} end
# # dom(::FData) = C
# # codom(::FData) = FinSets
# # do_ob_map(::FData, x) = x
# # do_hom_map(::FData, f) = f

# # struct FConstant <: Functor{C<:Cat, D<:Cat} end
# # dom(::FConstant) = C
# # codom(::FConstant) = D
# # do_ob_map(::FConstant, x) = x
# # do_hom_map(::FConstant, f) = id(x)

# # struct ConstantSheaf{S,F<:Functor} <: AbstractSheaf
# #   site::S,
# #   functor::F
# #   struct ConstantSheaf(site, F::Functor) end
# # end

# # struct Cosheaf{S<:AbstractSite, F<:Functor} <: AbstractSheaf
# #   site::S
# #   functor::F
# #   function Cosheaf(site::S, functor::F) where {S,F}
# #     category(site) == dom(functor) || throw(ExceptionFunctorSheafMismatch(site, functor))
# #     iscontravariant(functor) == false || throw(ExceptionFunctorCovariant(functor))
# #     new{S,F}(site, functor)
# #   end
# # end

end
