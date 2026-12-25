module

public import Isomorphism.LogSquared.PerfectRAM.Display
public import GIMachine.Quartic.Affine.Nonprincipal.Order

@[expose] public section

/-! # Testing the image order with a capped traversal -/

noncomputable section
set_option autoImplicit false
namespace GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.ShortPerfect.Marked

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.LogSquared.Models

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM GI.RAM.Formula GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.Large.Linear GI.RAM.First.Quartic.Inflation
open GI.LogSquared.Wide.Wire GI.LogSquared.Feedback
open scoped IsMulCommutative GI.Faithful.Layer.Slice


open GI.Vector.Affine.Job GI.RAM.First.Quartic.Inflation.Affine.Height
open GI.RAM.ShortRead

namespace Fields
variable {u : α → Source} (h : Fields Γ u)
    (j : ∀ i, (u i).w.Row) (hj : Num Γ (fun i => (j i).val))
variable (hp : Num Γ (fun i => (Scales.mk (u i).d).P))

include h hj hp

theorem small_test : Num Γ (fun i => bit ((u i).w.order ((u i).label (j i)) ≤
      Seed.cap (u i).d GI.LogSquared.Chief.tablePower)) :=
  h.seed.order_test (fun i => (u i).label (j i)) (h.factorGens j hj)
    (Sweep.Rank.num_power hp (max 33 GI.LogSquared.Chief.tablePower))

theorem image_order (hs : ∀ i, (u i).w.order ((u i).label (j i)) ≤
      Seed.cap (u i).d GI.LogSquared.Chief.tablePower) :
    Num Γ (fun i => (u i).w.order ((u i).label (j i))) :=
  h.seed.order (fun i => (u i).label (j i)) (h.factorGens j hj)
    (Sweep.Rank.num_power hp (max 33 GI.LogSquared.Chief.tablePower)) hs

end Fields

end GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.ShortPerfect.Marked
end
