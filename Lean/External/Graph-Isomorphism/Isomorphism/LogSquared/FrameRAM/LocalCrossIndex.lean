module

public import Isomorphism.LogSquared.FrameRAM.LocalCrossGate

@[expose] public section

/-! # Counting the exact transversal before charging any recursive calls -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

namespace Node
open GI.RAM.First.Quartic.LabelScheme
open scoped _root_.Classical
open GI.LogSquared.Models GI.LogSquared.Wide.Wire.CoordinatePlay.PrefixRead
open GI.RAM.ShortRead GI.LogSquared.Positions
namespace Local
open GI.LogSquared.Positions GI.RAM.Auxiliary.SingleExponential
attribute [local instance] Node.restrict Node.tower Node.coeffAlg Node.coeffTower Node.oppTower Node.eqH
open DualAxis GI.Service GI.LogSquared.Wide.Wire
open FrameTree FrameTree.Levels
namespace Cross
open GI.LogSquared.Coordinates GI.LogSquared.Wide.Wire.CoordinatePlay

theorem countIndex {a : α → Node} (h : Data Γ a) (K : ∀ i, Subgroup (a i).H)
    (t : Tests Γ a K) {cap : α → ℕ} (hc : Num Γ cap) (hi : ∀ i, (K i).index ≤ cap i) :
    Num Γ (fun i => (K i).index) := by
  let _ : ∀ i, Finite (a i).H := fun i => Finite.of_injective _ (a i).faithful
  let check := fun i (g : (a i).H) => decide (g ∈ K i)
  have ok : ∀ i g, check i g = true ↔ g ∈ K i := fun _ _ => decide_eq_true_iff
  have hm : GI.RAM.First.Affine.Chart.Seed.Matches Γ (fun i => cosets (K i))
      (fun _ => QuotientGroup.mk 1) (fun i => (a i).act) :=
    RowScan.matchesOfTest (fun i => (a i).act) h.degree K t
  have l := Solvable.Selection.tails_word K _ _ check ok h.degree hc h.seeds hi hm
  apply l.count.congr
  intro i
  rw [List.length_map]
  exact RightCosets.count (K i) (RightCosets.distinct _ _ (ok i) _ _)
    (tails_spec _ _ (ok i) _ _ (a i).seed_top (hi i)).2
end Cross
end Local

end Node

end GI.LogSquared.FrameRAM
end
