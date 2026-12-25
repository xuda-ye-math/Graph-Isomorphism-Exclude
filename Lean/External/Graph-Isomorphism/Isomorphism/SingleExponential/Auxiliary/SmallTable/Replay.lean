module

public import Isomorphism.SingleExponential.Auxiliary.SmallTable.Children

@[expose] public section

/-!
# Local replay on all ordered orbits

A row restriction is computed after the context is enlarged by a row
address. Each cluster answer is returned to the conjunction. Since
the local port never issues a further call, the empty tape ends at
the completed report with the exact result in its first frame.
-/

noncomputable section
set_option autoImplicit false

namespace GI.RAM.Auxiliary.SingleExponential.SmallTable

open Formula First First.Image First.Quartic.Inflation GI.Faithful GI.Tables
open GI.Tables.SingleExponential

open GI.Quartic.TableRAM GI.Quartic.TableRAM.Primitive
open GI.Quartic.OrdinaryRAM.Regular.Layers GI.RAM.ShortRead
open GI.Tables.Fixed GI.Tables.Label

open GI.RAM.Quartic.Aligned.Common

theorem extract {α : Type} {Γ : Formula.Context α} {u : α → Bits} {l : α → Script}
    (done : ∀ i, l i = []) (run : Plays Γ l u) : Word Γ u := by
  have served (i : α) : Served (l i) [] true [] := by
    rw [done]
    exact .endOf []
  have result := run id served (Word.const _ [])
  have frame : Word Γ (fun i => Driver.frame (u i) ++ []) :=
    (result.drop (Num.const _ 1)).congr fun _ => rfl
  exact (Fields.split frame).1

namespace Visible

variable {α : Type} {Γ : Formula.Context α} {q : α → Problem} (h : Visible Γ q)
    (hs : ∀ i, 1 ≤ (q i).s)

include h

theorem access (j : ∀ i, (q i).Index) (hj : Num Γ (fun i => (j i).val)) :
    Labelled.Interpreter.Access Γ (fun i => (q i).orbit (hs i) (j i)) := by
  let p := fun i => (q i).part (j i)
  have packet := h.slice hs j hj
  have rows := Restrict.rows_num (t := p) packet
  have cols := Restrict.columns_word (t := p) packet
  have grid := Restrict.matrix_word (t := p) packet
  refine ⟨⟨h.degree,h.degree,h.size,h.degree,rows,Num.const _ 0,Num.const _ 0,
    Num.const _ 0,Cap.fixed_power h.budget 3,h.parent,h.mask,h.points,cols,?_⟩,
    (h.home hs).ambient⟩
  intro β Δ e inc a b ha hb
  exact (Restrict.cell_word (h.degree.weaken inc) (rows.weaken inc)
    (grid.weaken inc) ha hb).congr fun i =>
      ((q (e i)).place (hs (e i))).grid_get ((q (e i)).cells (j (e i))) _ _

theorem runs :
    Labelled.Subsets.RunsAt Γ (fun i => (q i).place (hs i)) (fun i => (q i).all (hs i)) := by
  refine Primitive.Abelian.together (h.home hs) h.rows
    (fun i => (q i).call (hs i)) (h.port hs) ?_
  intro β Δ e inc j hj port
  exact Labelled.Clusters.solver _ ((h.weaken inc).access (fun i => hs (e i)) j hj) port

theorem positive : Word Γ (fun i => Solvable.reply (q i).u
    (Plan.answer (q i).number (q i).t (hs i))) := by
  apply extract _ (h.runs hs)
  intro i
  change (((q i).place (hs i)).log ((q i).all (hs i))).flatMap (fun _ => []) = ([] : Script)
  simp

end Visible

end GI.RAM.Auxiliary.SingleExponential.SmallTable
