module

public import Isomorphism.LogSquared.FrameRAM.Index
public import Isomorphism.LogSquared.CoordinateRAM.PointPrefixCosets

@[expose] public section

/-! # Derive both lists from an executable kernel test -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

namespace Node
attribute [local instance] restrict tower
variable {a : α → Node}

open GI.LogSquared.Wide.Wire.CoordinatePlay.PrefixRead

abbrev Tests (Γ : Formula.Context α) (a : α → Node) (K : ∀ i, Subgroup (a i).H) :=
  RowScan.Test (fun i => (a i).act) K Γ

theorem Data.tested (h : Data Γ a) (K : ∀ i, Subgroup (a i).H)
    (sol : ∀ i, Group.IsSolvable (K i)) (t : Tests Γ a K)
    {cap : α → ℕ} (hc : Num Γ cap) (hi : ∀ i, (K i).index ≤ cap i) : Solved Γ a := by
  classical
  let _ : ∀ i, Finite (a i).H := fun i => Finite.of_injective _ (a i).faithful
  let check := fun i (g : (a i).H) => decide (g ∈ K i)
  have ok : ∀ i g, check i g = true ↔ g ∈ K i := fun _ _ => decide_eq_true_iff
  let s := fun i => smallGenerators (K i) (check i) (ok i) (a i).seeds (cap i)
  let r := fun i => tails (K i) (check i) (ok i) (a i).seeds (cap i)
  have e : ∀ i, listGroup (s i) = K i := fun i =>
    (smallGenerators_spec _ _ (ok i) _ _ (a i).seed_top (hi i)).1
  have hm : GI.RAM.First.Affine.Chart.Seed.Matches Γ (fun i => cosets (K i))
      (fun _ => QuotientGroup.mk 1) (fun i => (a i).act) :=
    RowScan.matchesOfTest (fun i => (a i).act) h.degree K t
  refine h.cover s r (fun i => by rw [e]; exact sol i) (fun i => ?_) ?_ ?_
  · rw [e]
    exact (tails_spec _ _ (ok i) _ _ (a i).seed_top (hi i)).2
  · exact Solvable.Selection.small_word K _ _ check ok h.degree hc h.seeds hi hm
  · exact Solvable.Selection.tails_word K _ _ check ok h.degree hc h.seeds hi hm

end Node

end GI.LogSquared.FrameRAM
end
