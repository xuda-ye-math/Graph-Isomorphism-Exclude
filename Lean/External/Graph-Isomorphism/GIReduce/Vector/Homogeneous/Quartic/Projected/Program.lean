module

public import GIReduce.Vector.Homogeneous.Quartic.Projected.Price

@[expose] public section

/-!
# One ordinary projected-table dialogue for a full attachment

Compression is unconditional, even when the reply transcript is wrong.
The only uses of the gate are the compatibility proof and the subsequent
correctness argument. The gate is not inspected by the query program.
-/

noncomputable section

namespace GI.Faithful.Ordinary.Frame.Quartic.FullAttachment

open GI.FiniteAlgebra.Transport

variable {d e k : ℕ} {j : Internal d} {R : Frame j} {t : Raised.Plan} {hd : 5 ≤ d}
    {q : Rules} (a : FullAttachment R t e) (S : Core t hd k)
    (budget : Bounds t e (lateTable t) q) (h : a.gate)

def projectedProgram :
    R.ShortProgram t.rules (Tables.Answer (a.parent.problem.visible a.system).range) :=
  .charge (projectedFee t j)
    ((Ordinary.Table.run S.tables (a.projectedLimits S budget h)).bind fun b =>
      .done (Tables.shrink a.projectedTop b))

variable (f : R.ShortAnswers t.rules)

theorem projectedProgram_short :
    Tables.Compact (a.parent.top + Fintype.card a.labels) ((a.projectedProgram S budget h).run f) := by
  simp only [projectedProgram,Query.run,Query.run_bind]
  exact Tables.shrink_compact _ _

theorem projectedProgram_exact (hf : ValidShort f (a.projectedProgram S budget h)) :
    answers ((a.projectedProgram S budget h).run f) =
      Matches (a.parent.problem.newBlocks a.system)
        (a.parent.problem.projectEntries a.system a.cells) := by
  simp only [ValidShort,projectedProgram,Query.requests,Query.requests_bind,List.append_nil] at hf
  simp only [answers,projectedProgram,Query.run,Query.run_bind,Tables.shrink_exact]
  exact (Ordinary.Table.correct S.tables (a.projectedLimits S budget h) f S.correct S.priced hf).1.trans
    (a.parent.problem.projectInput_eq a.system a.cells (AttachmentOrder.number (I := a.labels)) h.1)

theorem projectedProgram_reject (hf : ValidShort f (a.projectedProgram S budget h))
    (hr : (a.projectedProgram S budget h).run f = none) :
    a.parent.pair.solutions = ∅ := by
  let A := a.parent.problem
  have he := a.projectedProgram_exact S budget h f hf
  rw [hr] at he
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

theorem projectedProgram_priced :
    (a.projectedProgram S budget h).localCost f ≤ work t j / 6 ∧
    ((a.projectedProgram S budget h).requests f).length ≤ calls t j / 6 := by
  obtain ⟨hw,hc,_⟩ := Ordinary.Table.priced S.tables (a.projectedLimits S budget h) f hd S.priced
  obtain ⟨hx,hy⟩ := a.projectedAllowance S budget h
  simp only [projectedProgram,Query.localCost,Query.localCost_bind,Nat.add_zero,
    Query.requests,Query.requests_bind,List.append_nil]
  exact ⟨(Nat.add_le_add_left hw _).trans hx,hc.trans hy⟩

end GI.Faithful.Ordinary.Frame.Quartic.FullAttachment
