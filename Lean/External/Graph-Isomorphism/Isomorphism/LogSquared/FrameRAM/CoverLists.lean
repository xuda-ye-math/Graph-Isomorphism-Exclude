module

public import Isomorphism.LogSquared.FrameRAM.Terminal

@[expose] public section

/-! # Compute a kernel presentation and a counted transversal before solving any fiber -/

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
open GI.LogSquared.Wide.Wire.CoordinatePlay

structure CoverLists (v : Node) (K : Subgroup v.H) (cap : ℕ) where
  basis : List v.H
  equal : listGroup basis = K
  reps : List v.H
  length : reps.length ≤ cap
  cover : Covers (listGroup basis) reps

theorem Data.lists (h : Data Γ a) (K : ∀ i, Subgroup (a i).H)
    (t : Tests Γ a K) {cap : α → ℕ} (hc : Num Γ cap) (hi : ∀ i, (K i).index ≤ cap i) :
    ∃ d : ∀ i, CoverLists (a i) (K i) (cap i),
      PermList Γ (fun i => (d i).basis.map (a i).act) ∧
      PermList Γ (fun i => (d i).reps.map (a i).act) := by
  classical
  let _ : ∀ i, Finite (a i).H := fun i => Finite.of_injective _ (a i).faithful
  let check := fun i (g : (a i).H) => decide (g ∈ K i)
  have ok : ∀ i g, check i g = true ↔ g ∈ K i := fun _ _ => decide_eq_true_iff
  let s := fun i => smallGenerators (K i) (check i) (ok i) (a i).seeds (cap i)
  let r := fun i => tails (K i) (check i) (ok i) (a i).seeds (cap i)
  have e : ∀ i, listGroup (s i) = K i := fun i =>
    (smallGenerators_spec _ _ (ok i) _ _ (a i).seed_top (hi i)).1
  have q : ∀ i, (r i).length ≤ cap i ∧ Covers (K i) (r i) :=
    fun i => tails_spec _ _ (ok i) _ _ (a i).seed_top (hi i)
  have hm : GI.RAM.First.Affine.Chart.Seed.Matches Γ (fun i => cosets (K i))
      (fun _ => QuotientGroup.mk 1) (fun i => (a i).act) :=
    PrefixRead.RowScan.matchesOfTest (fun i => (a i).act) h.degree K t
  refine ⟨fun i => ⟨s i,e i,r i,(q i).1,by rw [e]; exact (q i).2⟩,?_,?_⟩
  · exact Solvable.Selection.small_word K _ _ check ok h.degree hc h.seeds hi hm
  · exact Solvable.Selection.tails_word K _ _ check ok h.degree hc h.seeds hi hm

end Node

end GI.LogSquared.FrameRAM
end
