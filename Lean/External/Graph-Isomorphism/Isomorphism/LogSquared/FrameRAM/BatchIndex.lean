module

public import Isomorphism.LogSquared.FrameRAM.TransversalCap

@[expose] public section

/-! # Charge the corrected index by the square of the batch label budget -/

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

open GI.LogSquared.Positions Support
variable (v : Node) (l : List v.v.P.I) (k : ℕ) (j : Fin (words l.length k).length)

abbrev batchCap := Passive.cap (v.batch l k j) v.v.P.u

theorem cutIndex :
    (v.cutGroup (v.batch l k j)).index ≤ v.batchCap l k j := by
  let _ := Finite.of_injective _ v.faithful
  let B := v.batch l k j
  have t := (Discrepancy.bounds v.v.q.task.action B (Passive.joint _ _ _ v.detects)
    v.v.P.u v.v.P.w (fun i _ => v.v.P.size i) (fun i _ => v.v.P.periods i)).1
  rw [Subgroup.index_eq_card]
  exact t

abbrev cutList := SmallMeet.restrict v.seeds (v.cutGroup (v.batch l k j)) (v.batchCap l k j)

variable {l : ∀ i, List (a i).v.P.I} {ys : ∀ i, List (a i).Y}
    {k : α → ℕ} (span : SpanRead Γ a l k) (j : ∀ i, Fin (words (l i).length (k i)).length)

include span in
theorem Entry.cutRows (h : Entry Γ a l) (p : PointsRead Γ a ys)
    (large : ∀ i, (a i).z.M < (a i).v.active) (hj : Num Γ (fun i => (j i).val)) :
    let s := fun i => (a i).cutList (l i) (k i) (j i)
    PermList Γ (fun i => (s i).map (a i).act) ∧
      ∀ i, listGroup (s i) = (a i).cutGroup ((a i).batch (l i) (k i) (j i)) := by
  let B := fun i => (a i).batch (l i) (k i) (j i)
  let K := fun i => (a i).cutGroup (B i)
  have hk := fun i => (a i).cutIndex (l i) (k i) (j i)
  have b := h.enumerationCap span j hj large
  dsimp only [cutList]
  refine ⟨SmallMeet.compute _ (fun i => (a i).faithful) h.degree _ b h.seeds K hk ?_,?_⟩
  · intro β Δ e inc g hg
    exact (h.pull inc).cutBit _ (p.pull inc)
      ((h.pull inc).batchMask (span.pull inc) _ (hj.weaken inc)) g hg
  intro i
  let _ := Finite.of_injective _ (a i).faithful
  rw [SmallMeet.correct _ _ _ (hk i),(a i).seed_top,inf_eq_left.mpr le_top]

end Node

end GI.LogSquared.FrameRAM
end
