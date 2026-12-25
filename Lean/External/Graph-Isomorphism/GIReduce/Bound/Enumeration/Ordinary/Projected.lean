module

public import GIReduce.Bound.Enumeration.Ordinary.Prepared
public import GIReduce.Bound.Enumeration.Ordinary.Enlarged
public import GIReduce.Vector.Homogeneous.Quartic.Projected.Quota

@[expose] public section

/-!
# Projected table requests and simultaneous lift prices
-/

noncomputable section

namespace GI.Faithful.Ordinary.Frame.Enumeration

abbrev FullAttachment {d : ℕ} {j : Internal d} (R : Frame j) (t : Raised.Plan) (e : ℕ) :=
  GI.Faithful.Ordinary.Frame.Quartic.FullAttachment R t e

namespace FullAttachment

export GI.Faithful.Ordinary.Frame.Quartic.FullAttachment (table_width)

end FullAttachment
end GI.Faithful.Ordinary.Frame.Enumeration

namespace GI.Faithful.Ordinary.Frame.Enumeration.FullAttachment

open GI.Bound GI.Simple GI.Faithful.Linked

variable {d e k : ℕ} {j : Internal d} {R : Frame j} {t : Raised.Plan} {hd : 5 ≤ d}
    {q : Rules} (a : FullAttachment R t e) (S : Core t hd k)
    (budget : Bounds t e (lateTable t) q) (h : a.gate)

include S budget in
theorem projectedLimits :
    Ordinary.Table.Limits R t.rules t.rates a.projectedTop (a.projectedTable h) := by
  let p := OrbitSolver.domain t
  have fit := paired (budget.late j)
  have U := (Paired.supplied t.a p t.depth t.rates j).widen
    (fit.toRulesWithin.trans (t.other_within j))
  have hm := a.projectedMeasure S budget.paths h
  have ht := a.top_bound S.models S.estimates budget.paths
  refine ⟨?_,?_,?_,?_⟩
  · apply le_trans _ U.support.bits
    rw [Matching.bits,Matching.packet_eval,Monomial.substitute_eval]
    exact Nat.pow_le_pow_left (Monomial.mono_size _ _ hm) _
  · apply ht.trans
    apply le_trans _ (Nat.mul_le_mul_left _ U.room)
    rw [Raised.ambient,Monomial.product_eval]
    apply le_trans _ (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _
      (Monomial.pos _ (Scales.mk d).P_pos (Nat.succ_pos _))))
    apply le_trans _ (Nat.mul_le_mul_left _ (Raised.increase_eval j t.depth))
    rw [Nat.mul_add,Nat.mul_one]
    exact Nat.add_le_add (by unfold Frame.scale; omega)
      (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  · apply le_trans _ (Nat.le_mul_of_pos_left _ (Nat.succ_pos R.maxLog))
    apply le_trans _ U.support.degree
    apply le_trans _ (Monomial.plus_eval _ _ (Scales.mk d).P_pos (Frame.log_pos j))
    rw [Monomial.substitute_eval]
    refine Nat.add_le_add (Monomial.mono_size _ _ ?_) (by simp [Monomial.eval])
    rw [Matching.logs,Monomial.eval,pow_one]
    exact (Matching.packet _).log_substitute _ hm
  intro hz
  rw [hz,Nat.zero_add] at ht
  exact ht.trans (Nat.pow_le_pow_right
    ((by decide : 0 < 2).trans_le (CurrentTop.parameter_min _ _)) U.index)

end GI.Faithful.Ordinary.Frame.Enumeration.FullAttachment

namespace GI.Faithful.Ordinary.Frame.Enumeration.FullAttachment

open GI.Bound GI.Faithful.Linked

variable {d e k : ℕ} {j : Internal d} {R : Frame j} {t : Raised.Plan} {hd : 5 ≤ d}

private theorem right {T N : ℕ} (hp : 0 < T) (hn : 2 ≤ N) (a b : Monomial) :
    b.eval T N ≤ (a.plus b).eval T N :=
  (Nat.le_add_left _ _).trans (Monomial.plus_eval _ _ hp hn)

private theorem tableCost (hd : 5 ≤ d) (r : Tables.Rates) (p : Monomial)
    {n L : ℕ} (hL : 2 ≤ L) (hl : L ≤ p.eval (Scales.mk d).P j.measure)
    (hm : n ≤ (Matching.packet p).eval (Scales.mk d).P j.measure) :
    L^(64+r.operation) + (Ordinary.Table.price r).work.eval (Scales.mk d).F n ≤
      (Paired.work r p).eval (Scales.mk d).F j.measure ∧
    (Ordinary.Table.price r).calls.eval (Scales.mk d).P n ≤
      (Input.linkedCalls r p).eval (Scales.mk d).P j.measure := by
  have h₂ := (by decide : 2 ≤ 16).trans j.min_measure
  have hf := (Scales.mk d).F_pos
  have hp := (Scales.mk d).P_pos
  have hq := p.work_eval (sc := Scales.mk d) ((by decide : 2 ≤ 5).trans hd) j.measure
  have hw := hl.trans hq
  rw [Matching.packet_eval] at hm
  constructor
  · apply le_trans _ (right hf h₂ _ _)
    apply le_trans _ (right hf h₂ _ _)
    apply le_trans _ (right hf h₂ _ _)
    rw [Matching.work,Monomial.substitute_eval]
    apply le_trans _ (Monomial.plus_eval _ _ hf (hL.trans hw))
    apply Nat.add_le_add
    · rw [Monomial.eval,pow_zero,one_mul]
      exact (Nat.pow_le_pow_left hw _).trans
        (Nat.pow_le_pow_right ((by decide : 0 < 2).trans_le (hL.trans hw))
          (by unfold Matching.Problem.exponent; omega :
            64 + r.operation ≤ Matching.Problem.exponent r.operation))
    rw [Monomial.substitute_eval]
    apply Monomial.mono_size
    rw [Monomial.eval,pow_zero,one_mul]
    exact hm.trans (Nat.pow_le_pow_left hq 14)
  apply le_trans _ (right hp h₂ _ _)
  rw [Matching.calls,Monomial.substitute_eval]
  change _ ≤ ((Ordinary.Table.price r).calls.substitute ⟨0,14⟩).eval _ _
  rw [Monomial.substitute_eval]
  apply Monomial.mono_size
  rw [Monomial.eval,pow_zero,one_mul]
  exact hm

variable {q : Rules} (a : FullAttachment R t e) (S : Core t hd k)
    (budget : Bounds t e (lateTable t) q) (h : a.gate)

def projectedFee (t : Raised.Plan) (j : Internal d) := (vectorSize t j)^(64+t.rates.operation)

include S budget in
theorem projectedAllowance :
    projectedFee t j + (Ordinary.Table.price t.rates).work.eval (Scales.mk d).F
      ((a.projectedTable h).measure a.projectedTop) ≤ work t j / 6 ∧
    (Ordinary.Table.price t.rates).calls.eval (Scales.mk d).P
      ((a.projectedTable h).measure a.projectedTop) ≤ calls t j / 6 := by
  have h₂ := (by decide : 2 ≤ 16).trans
    (j.min_measure.trans (budget.paths.self_raised R).measure)
  have hL : 2 ≤ vectorSize t j := h₂.trans (Nat.le_self_pow (by decide : 39 ≠ 0) _)
  have hs := tableCost hd t.rates _ hL (table_width t.a (OrbitSolver.domain t) j)
    (a.projectedMeasure S budget.paths h)
  have fit := paired (budget.late j)
  exact ⟨hs.1.trans (fit.localWork.trans
    ((previous_work hd _ _).trans (half_stage_work hd budget.paths j))),
    hs.2.trans (fit.localCalls.trans (half_stage_calls budget.paths j))⟩

end GI.Faithful.Ordinary.Frame.Enumeration.FullAttachment

namespace GI.Faithful.Ordinary.Frame.Enumeration.FullAttachment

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

end GI.Faithful.Ordinary.Frame.Enumeration.FullAttachment
