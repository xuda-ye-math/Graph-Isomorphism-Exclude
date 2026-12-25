module

public import GIReduce.Bound.LogSquared.VectorRoute.Costs

@[expose] public section

/-!
# All top vector pairs from the homogeneous service on the last restriction
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.VectorRoute
open GI.Bound GI.Faithful GI.Faithful.Ordinary GI.Tables
open GI.Faithful.Ordinary.Frame GI.Faithful.Ordinary.Frame.Mixed
open Track Equations
variable {d w u a b k m e work calls s n p t v : ℕ} {j g : Internal d} {c : Rules}
    {R : Frame j} {F : Frame g} {hd : 5 ≤ d} {y : Track.Ticket R e}
    [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {N : GI.Vector.Affine.Frame.{0,0} p P d}

open scoped GI.Faithful.Layer.Slice
open Focused
variable (main : GI.CFSG) (y : Track.Ticket R e)
    (A C : Monomial) (hw : Early.required e ≤ w) (hu : Early.sources e w ≤ u)
    (fee : ℕ) (r : Tables.Rates) (he : max GI.LogSquared.Models.orderPower 32 ≤ w+1)
    (hf : fee ≤ Cost.workFee j b) (hr : tablePower e ≤ w)

variable {l : ℕ} (hd : 5 ≤ d)
    (D : Leaf y (Early.rules e w A C) w u (Cost.workFee j m) (Cost.limit j t))

def pairs : PairCases y (Early.rules e w A C) hd w u l
    (Cost.workFee j (vectorWork e r w b m)) (Cost.limit j (topCalls r w t)) := by
  intro g F en ht hg q z ho _
  let Z := z.through ht ho
  have hs := Z.simple q.task.leaf.simple
  have hp : 0 < Z.frame.dimension := q.task.leaf.positive
  have hb := z.size ht ho
  have hl := (q.task.top_size F ht).trans en.top
  have hn := single (hd := hd) hg
  let H := tables (hd := hd) (N := Z.frame) main y A C hw hu fee r he hf hr Z.bounded hn hl
  let L := GI.Vector.Affine.Frame.Chief.descend Z.frame hs hp
  exact raise (procedure y D Z.bounded hb hn hl (top_source z ht ho) hs hp H fee)
    (charge fee r hf hr hg hb F L) (requests r hr hg hb)


end GI.LogSquared.Wide.VectorRoute
end
