module

public import Isomorphism.LogSquared.FrameRAM.Pivot

@[expose] public section

/-! # Test membership in the pivot and in each enlarged batch -/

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

open Support FrameTree
variable {l : ∀ i, List (a i).v.P.I}

def batch (v : Node) (s : List v.v.P.I) (k : ℕ) (j : Fin (words s.length k).length) :=
  seed v.v.P.u s v.z.M ∪ atRow s k j

theorem Entry.pivot (h : Entry Γ a l) :
    Mask Γ a l (fun i => seed (a i).v.P.u (l i) (a i).z.M) := by
  intro β Δ e inc x hx
  let m := fun i => (l (e i)).length
  have b := h.pull inc
  have s : Num Δ (fun i => before (a (e i)).v.P.u (l (e i)) (x i)) :=
    b.count.sumFin (f := fun i k => if k.val < (x i).val then
      (a (e i)).v.P.u ((l (e i)).get k) else 0)
      ((Num.finIndex Δ m).iteLt (hx.liftFin m) b.weight (Num.const _ 0))
  apply (((Num.const Δ 2).mul s).iteLt b.cutoff (Num.const Δ 1) (Num.const Δ 0)).congr
  intro i
  rw [pivot_mem _ _ (h.distinct (e i))]
  split
  · exact (bit_true ‹_›).symm
  · exact (bit_false ‹_›).symm

theorem Entry.batchMask (h : Entry Γ a l) {k : α → ℕ} (w : SpanRead Γ a l k)
    (j : ∀ i, Fin (words (l i).length (k i)).length) (hj : Num Γ (fun i => (j i).val)) :
    Mask Γ a l (fun i => batch (a i) (l i) (k i) (j i)) := by
  intro β Δ e inc x hx
  apply (bit_not (bit_and (bit_not (h.pivot inc x hx))
    (bit_not (h.mask w j hj inc x hx)))).congr
  intro i
  apply congrArg bit
  simp only [batch,Finset.mem_union]
  exact propext (by tauto)

end Node

end GI.LogSquared.FrameRAM
end
