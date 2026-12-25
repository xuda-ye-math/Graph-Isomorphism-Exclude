module

public import GIReduce.Bound.LogSquared.Synchronized.Table

@[expose] public section

/-!
# Projection rejection and compact results for all replies
-/
noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.VectorEntry.FullAttachment
open GI.Bound GI.Tasks GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.Vector.Homogeneous GI.FiniteAlgebra.Transport
open GI.Abelian.Preliminary Track Focused
variable {d e w u n l t work calls : ℕ} {j : Internal d} {R : Frame j} {c : Rules}
    (a : FullAttachment R e)
variable (h : a.gate) (main : GI.CFSG) (U : Early.Space R c l t n e)
    (T : TablesAt R c l t n work calls)

abbrev Projected := Tables.Answer (a.parent.problem.visible a.system).range

def projectedGood : a.Projected → Prop
  | none => a.parent.pair.solutions = ∅
  | some b => b.solutions = Matches (a.parent.problem.newBlocks a.system)
      (a.parent.problem.projectEntries a.system a.cells)

def project (fee : ℕ) : Dialogue R c l t a.Projected :=
  .charge fee ((a.table h main U T).body.bind fun b => .done (Tables.shrink a.projectedTop b))

variable (fee : ℕ) (f : Inputs R c l t)

theorem short_result :
    Tables.Compact (a.parent.top + Fintype.card a.labels) ((a.project h main U T fee).run f) :=
  by
    simp only [project,Query.run,Query.run_bind]
    exact Tables.shrink_compact _ _

theorem project_price :
    (a.project h main U T fee).localCost f ≤ fee + work ∧
    ((a.project h main U T fee).requests f).length ≤ calls := by
  simp only [project,Query.localCost,Query.localCost_bind,Nat.add_zero,
    Query.requests,Query.requests_bind,List.append_nil]
  obtain ⟨hw,hc⟩ := (a.table h main U T).priced f
  exact ⟨Nat.add_le_add_left hw _,hc⟩

theorem project_correct (hf : Checks f (a.project h main U T fee)) :
    a.projectedGood ((a.project h main U T fee).run f) := by
  have he : answers ((a.project h main U T fee).run f) =
      Matches (a.parent.problem.newBlocks a.system)
        (a.parent.problem.projectEntries a.system a.cells) := by
    simp only [Checks,project,Query.requests,Query.requests_bind,List.append_nil] at hf
    simp only [answers,project,Query.run,Query.run_bind,Tables.shrink_exact]
    exact ((a.table h main U T).exact f hf).1.trans
      (a.parent.problem.projectInput_eq a.system a.cells (AttachmentOrder.number (I := a.labels)) h.1)
  cases hb : (a.project h main U T fee).run f with
  | some b => rw [hb] at he; exact he
  | none =>
    rw [hb] at he
    let A := a.parent.problem
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro g hg
    have hs := (A.cells_solve a.system a.parent.pair a.cells h.1).ge hg
    suffices A.visibleTop a.system g ∈ Matches (A.newBlocks a.system)
        (A.projectEntries a.system a.cells) from he.ge this
    intro i
    apply (A.projectEntries_iff a.system a.cells h.1 i _ _).mpr
    refine ⟨rfl,g,?_,(A.oldPart_apply a.system g).symm⟩
    rw [A.newBlocks_apply]
    exact hs i

end GI.LogSquared.Wide.VectorEntry.FullAttachment
end
