module

public import Isomorphism.LogSquared.RelativeRAM.Series.Orbits

@[expose] public section

/-! # Recovering canonical child rows without listing the quotient -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4500
set_option maxHeartbeats 820000
namespace GI.LogSquared.Wide.Wire.RelativeCascade

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Quartic.Inflation
open GI.RAM.Quartic GI.RAM.Quartic.Focus GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.LogSquared.Feedback GI.LogSquared.Wide.Focused

open GI.Tables GI.Tables.Fixed GI.Faithful.Ordinary.Table.Local
open GI.Vector.Homogeneous.Terminal

open GI.LogSquared.Wide.Wire.RelativeRun GI.ChiefStep Factors.FirstLayer
open GI.RAM.Quartic.Aligned.Common
open GI.Graph.FirstPlans.Frame.Layers (packet columns)
open GI.Quartic.OrdinaryRAM (Call)

variable {α : Type} {Γ : Formula.Context α}

namespace Row
variable {x : Fiber} (v : Row x)

theorem least (a : Fin v.p.count) (i : Fin v.n) (hi : v.p.layer.parent i = a) :
    (v.p.child a).val ≤ i.val := by
  obtain ⟨j,rfl⟩ := v.p.layer.child_index a hi
  have hs : (v.p.layer.children a).points.Pairwise (· < ·) :=
    (List.pairwise_lt_finRange v.n).filter _
  let k : (v.p.layer.children a).Index := ⟨0,v.p.layer.positive a⟩
  have hk : k ≤ j := Nat.zero_le _
  rcases hk.eq_or_lt with rfl | lt
  · exact le_rfl
  · exact (List.pairwise_iff_get.mp hs k j lt).le

end Row

variable {x : α → Fiber} {v : ∀ i, Row (x i)}

namespace Seen
variable (h : Seen Γ v)
include h

theorem parent (j : ∀ i, Fin (v i).n) (hj : Num Γ (fun i => (j i).val)) :
    Num Γ (fun i => ((v i).p.layer.parent (j i)).val) :=
  h.orbits.parent j hj

theorem least (j : ∀ i, Fin (v i).p.count) (hj : Num Γ (fun i => (j i).val)) :
    Num Γ (fun i => ((v i).p.child (j i)).val) := by
  let n := fun i => (v i).n
  have hp := (h.orbits.liftFin n).parent Sigma.snd (Num.finIndex Γ n)
  refine firstFin h.rows (p := fun i a => (v i).p.layer.parent a = j i) ?_
    (fun i => (v i).p.child (j i)) (fun i => (v i).p.child_parent (j i))
    (fun i a hlt hi => Nat.not_le_of_gt hlt ((v i).least _ _ hi))
  apply (hp.iteEq (hj.liftFin n) (Num.const _ 1) (Num.const _ 0)).congr
  intro b
  split
  · exact (bit_true (Fin.ext ‹_›)).symm
  · exact (bit_false (Fin.ne_of_val_ne ‹_›)).symm

end Seen

end GI.LogSquared.Wide.Wire.RelativeCascade
end
