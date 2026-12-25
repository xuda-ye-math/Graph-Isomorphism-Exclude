module

public import GIReduce.Bound.LogSquared.Equations.Head

@[expose] public section

/-!
# Running the comparison algorithm on the actual top image
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Equations
open GI.Bound GI.Faithful GI.Faithful.Ordinary GI.Tasks
open GI.Faithful.Ordinary.Frame GI.Faithful.Ordinary.Frame.Mixed
open Track
open scoped IsMulCommutative GI.Faithful.Layer.Slice
universe i
variable {d w u a b k m e work calls : ℕ} {j g : Internal d} {c : Rules}
    {R : Frame j} {F : Frame g} {hd : 5 ≤ d} {y : Track.Ticket R e}
    {X : Tariff.Auxiliary.{i}} (go : Respond R e X c w u (Sum.inl y))
    (q : Affine.Raw.Item F hd)

open Focused
variable {q} (z : Request q k) (ht : F.Exact) (ho : q.task.topOnly F)

def numbering : Numbered d F.degree (q.task.top F).range where
  action := (q.task.top F).range.subtype
  injective := (q.task.top F).range.subtype_injective
  gens := (z.through ht ho).frame.gens
  generated := (z.through ht ho).frame.generated
  classBound := (z.through ht ho).bounded

variable (main : GI.CFSG) (y : Track.Ticket R e) (entry : y.frame.Entry F)
    (A C : Monomial) (hw : Early.required e ≤ w) (hu : Early.sources e w ≤ u)
    (fee : ℕ) (r : Tables.Rates) (he : max GI.LogSquared.Models.orderPower 32 ≤ w+1)
    (hf : fee ≤ Cost.workFee j b)

include entry hw hu he hf in
def imageMatch (x : Tables.Input (q.task.top F).range)
    (hx : x.measure (numbering z ht ho) ≤ Origin.size j w w) :
    Match R (Early.rules e w A C) w u (Cost.workFee j (Hierarchy.exponent r w b))
      (Cost.limit j (Hierarchy.exponent r w 0)) F.degree x :=
  headMatch main y (Early.ready R A C hw hu) (numbering z ht ho)
    ((q.task.top_size F ht).trans entry.top)
    (Hierarchy.atOrigin fee main he r hd hf) x hx


end GI.LogSquared.Wide.Equations
end
