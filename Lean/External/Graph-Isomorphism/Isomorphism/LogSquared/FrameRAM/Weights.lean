module

public import Isomorphism.LogSquared.FrameRAM.Amount

@[expose] public section

/-! # Sum active widths in the displayed order and decide whether to stop -/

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

structure Weights (Γ : Formula.Context α) (a : α → Node)
    (l : ∀ i, List (a i).v.P.I) : Prop extends Sites Γ a l where
  distinct : ∀ i, (l i).Nodup
  weight : Num (Γ.bindFin fun i => (l i).length) (fun z => (a z.1).v.P.u ((l z.1).get z.2))

variable {l : ∀ i, List (a i).v.P.I}

theorem Weights.amount (w : Weights Γ a l) : Num Γ (fun i => (a i).v.active) := by
  apply (w.count.sumFin (f := fun i j => (a i).v.P.u ((l i).get j)) w.weight).congr
  intro i
  have all : (l i).toFinset = Finset.univ :=
    Finset.eq_univ_of_forall fun j => List.mem_toFinset.mpr (w.full i j)
  rw [← Fin.sum_ofFn]
  simp only [List.get_eq_getElem]
  rw [List.ofFn_getElem_eq_map (l i) (a i).v.P.u,
    ← List.sum_toFinset _ (w.distinct i),all]
  rfl

theorem Weights.stop (w : Weights Γ a l) (m : Num Γ (fun i => (a i).z.M)) :
    Num Γ (fun i => bit ((a i).v.active ≤ (a i).z.M)) := by
  apply (w.amount.iteLe m (Num.const Γ 1) (Num.const Γ 0)).congr
  intro i
  split
  · exact (bit_true ‹_›).symm
  · exact (bit_false ‹_›).symm

end Node

end GI.LogSquared.FrameRAM
end
