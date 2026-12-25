module

public import Isomorphism.LogSquared.FrameRAM.BatchIndex

@[expose] public section

/-! # Read a covering list of translates for the corrected subgroup -/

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

open GI.LogSquared.Wide.Wire.CoordinatePlay.PrefixRead Support
open scoped _root_.Classical
variable (v : Node) (l : List v.v.P.I) (k : ℕ) (j : Fin (words l.length k).length)
local notation "K" => (v.cutGroup (v.batch l k j))

def cutTails := tails K (fun g => decide (g ∈ K)) (fun _ => decide_eq_true_iff)
  v.seeds (v.batchCap l k j)

theorem cutCover :
    Covers K (v.cutTails l k j) := by
  let _ := Finite.of_injective _ v.faithful
  exact (tails_spec K _ (fun _ => decide_eq_true_iff) _ _ v.seed_top
    (v.cutIndex l k j)).2

variable {l : ∀ i, List (a i).v.P.I} {ys : ∀ i, List (a i).Y}
    {k : α → ℕ} (span : SpanRead Γ a l k) (j : ∀ i, Fin (words (l i).length (k i)).length)

include span in
theorem Entry.tailRows (h : Entry Γ a l) (p : PointsRead Γ a ys)
    (large : ∀ i, (a i).z.M < (a i).v.active) (hj : Num Γ (fun i => (j i).val)) :
    PermList Γ (fun i => ((a i).cutTails (l i) (k i) (j i)).map (a i).act) := by
  let L := fun i => (a i).cutGroup ((a i).batch (l i) (k i) (j i))
  let _ : ∀ i, Finite (a i).H := fun i => Finite.of_injective _ (a i).faithful
  have b := h.enumerationCap span j hj large
  have ht : Tests Γ a L := by
    intro β Δ e inc g hg
    exact (h.pull inc).cutBit _ (p.pull inc)
      ((h.pull inc).batchMask (span.pull inc) _ (hj.weaken inc)) g hg
  have hm : GI.RAM.First.Affine.Chart.Seed.Matches Γ (fun i => cosets (L i))
      (fun _ => QuotientGroup.mk 1) (fun i => (a i).act) :=
    RowScan.matchesOfTest (fun i => (a i).act) h.degree L ht
  exact Solvable.Selection.tails_word L _ _ (fun i g => decide (g ∈ L i))
    (fun _ _ => decide_eq_true_iff) h.degree b h.seeds
    (fun i => (a i).cutIndex (l i) (k i) (j i)) hm

end Node

end GI.LogSquared.FrameRAM
end
