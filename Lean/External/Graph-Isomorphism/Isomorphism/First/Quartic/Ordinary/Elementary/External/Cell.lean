module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Board

@[expose] public section

/-!
# Only genuine child requests use the homogeneous solver
-/

noncomputable section

namespace GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.External

open GI.RAM GI.RAM.Formula GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.Large.Linear GI.RAM.First.Quartic.Inflation
open Layers


open GI.RAM.First.Quartic.Inflation.Affine.Induced

namespace Board

variable (z : Board) (i j : z.Row)

def trivial := z.left i = 0 ∨ z.right j = 0

theorem degenerate (h : z.trivial i j) :
    z.s.trace (z.cell i j) = [] ∧
      (z.cells (i,j)).data = (shortCut z.C.child (z.left i) (z.right j)).data := by
  rw [z.cell_value i j]
  unfold cell
  rw [singular z.C.child h]
  exact ⟨rfl,rfl⟩

variable (hn : ¬z.trivial i j)

def request : z.C.child.VectorPair :=
  ⟨z.left i,z.right j,(not_or.mp hn).1,(not_or.mp hn).2⟩

theorem child :
    z.cell i j = (z.A (z.request i j hn)).bind fun x => .done (z.C.child.clip x) := by
  unfold cell
  rw [regular z.C.child (not_or.mp hn).1 (not_or.mp hn).2]
  rfl

theorem child_log :
    z.s.trace (z.A (z.request i j hn)) = z.s.trace (z.cell i j) := by
  unfold Port.trace
  rw [z.child i j hn,Query.requests_bind,Query.requests,List.append_nil]

variable (hf : z.s.valid z.plan)

include hf

theorem child_valid : z.s.valid (z.A (z.request i j hn)) := by
  intro q hq
  apply z.cell_valid hf i j q
  rw [z.child i j hn,Query.requests_bind]
  exact List.mem_append_left _ hq

theorem child_answer :
    (z.cells (i,j)).data = (z.A (z.request i j hn)).run z.s.f := by
  rw [z.cell_value,z.child i j hn,Query.run_bind,Query.run]
  exact GI.Vector.Affine.Frame.clip_eq _ (z.exact _ (z.child_valid i j hn hf)).2

end Board

end GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.External
