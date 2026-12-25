module

public import GIReduce.Bound.Enumeration.Ordinary.Controller
public import GIReduce.Bound.Enumeration.Exact.Priced
public import GIReduce.Bound.Ordinary.Enlarge.Quartic.Solver

@[expose] public section

/-!
# From balanced callbacks to the priced residual

The structural visit count multiplies work and the number of
requests. Each individual packet retains its original limit.
Both linear exits use the same short scale as their source.
-/

open scoped GI.Vector.Affine.Job.Seed.DirectTables

noncomputable section

namespace GI.Faithful.Ordinary.Frame.Enumeration

open GI.Bound

variable {d k e : ℕ} {hd : 5 ≤ d} {t : Raised.Plan}

structure Active (t : Raised.Plan) (e : ℕ) (hd : 5 ≤ d) (k : ℕ) where
  atRoot : ∀ {j : Internal d} (R : Frame j), R.Exact → 0 < R.taskMass → Addresses R t e hd k

private theorem allowance {T N : ℕ} {p : Monomial} (h : 2 ≤ p.eval T N) :
    3 ≤ ((Monomial.mk 0 4).substitute p).eval T N := by
  rw [Monomial.substitute_eval,Monomial.eval,pow_zero,one_mul]
  exact (by decide : 3 ≤ 2^4).trans (Nat.pow_le_pow_left h _)

private theorem size (h : Mixed.Budget t e) (j : Internal d) :
    2 ≤ t.domain.eval (Scales.mk d).P j.measure :=
  ((by decide : 2 ≤ 16).trans j.min_measure).trans
    ((Mixed.packet_original d _ e).trans (h.domain d _))

theorem stage_work (hd : 5 ≤ d) (h : Mixed.Budget t e) (j : Internal d) :
    localWork t.other j ≤ work t j / 3 := by
  have hf := GI.Enumeration.work_pos d
  have h2 := (by decide : 2 ≤ 16).trans j.min_measure
  have hm := (size h j).trans
    (t.domain.work_eval (sc := Scales.mk d) ((by decide : 2 ≤ 5).trans hd) _)
  have hq := hm.trans (GI.Enumeration.old_eval_le hd _ _)
  rw [Nat.le_div_iff_mul_le (by decide : 0 < 3),Nat.mul_comm]
  apply le_trans _ (Monomial.plus_eval _ _ hf h2)
  apply le_trans _ (Nat.le_add_left _ _)
  rw [Monomial.product_eval]
  exact Nat.mul_le_mul (allowance hq)
    ((Nat.le_add_right _ _).trans (Monomial.plus_eval _ _ hf h2))

theorem stage_calls (h : Mixed.Budget t e) (j : Internal d) :
    localCalls t.other j ≤ calls t j / 3 := by
  rw [Nat.le_div_iff_mul_le (by decide : 0 < 3),Nat.mul_comm]
  change _ ≤ t.totalCalls.eval (Scales.mk d).P j.measure
  rw [Raised.Plan.totalCalls,Monomial.product_eval]
  exact Nat.mul_le_mul (allowance (size h j))
    ((Nat.le_add_right _ _).trans (Monomial.plus_eval _ _ (Scales.mk d).P_pos
      ((by decide : 2 ≤ 16).trans j.min_measure)))

end GI.Faithful.Ordinary.Frame.Enumeration

namespace GI.Faithful.Ordinary.Frame.Enumeration

open GI.Bound GI.Simple GI.Height GI.Tasks

set_option exponentiation.threshold 1024

variable {d k e : ℕ} {hd : 5 ≤ d} {j : Internal d} {R : Frame j}
    {t : Raised.Plan} {table q c : Rules}

/-- Preserve the original small request scale up to the final export. -/
def limits (c : Rules) (j : Internal d) : Query.Limits :=
  ⟨localWork c j,localCalls c j,c.prices.bits.eval (Scales.mk d).P j.measure⟩

private theorem visits_eval (T N : ℕ) : Rules.visitPower.eval T N = N^(GI.Bound.HeightScale.visitExponent) := by
  rw [Rules.visitPower,Monomial.eval,pow_zero,one_mul]

theorem run_price (A : R.Execution c) (f : ∀ z : R.Request c, z.val.Reply)
    (models : GI.CFSG.Factors) (est : OuterBudget.EstimatesAt GI.CFSG.Scale.floor)
    (hb : A.program.Balanced) (hp : A.program.Priced (localWork c j) (localCalls c j)) :
    Query.Within (fun z => z.val.measure) f A.run (limits c.aggregate j) := by
  have hc := A.count f models est hb
  refine ⟨?_,?_,fun z _ => z.property.bits⟩
  · rw [Execution.run,Query.localCost_bind,Query.localCost,add_zero]
    change _ ≤ (Rules.visitPower.product c.prices.work).eval (GI.Enumeration.workScale d) j.measure
    rw [Monomial.product_eval,visits_eval]
    exact (A.program.localCost _ f hp).trans (Nat.mul_le_mul_right _ hc)
  rw [Execution.run,Query.requests_bind,Query.requests,List.append_nil]
  change _ ≤ (Rules.visitPower.product c.prices.calls).eval (Scales.mk d).P j.measure
  rw [Monomial.product_eval,visits_eval]
  exact (A.program.requests _ f hp).trans (Nat.mul_le_mul_right _ hc)

theorem expand_price (A : R.Execution c) (f : ∀ z : R.Request c.aggregate, z.val.Reply)
    (models : GI.CFSG.Factors) (est : OuterBudget.EstimatesAt GI.CFSG.Scale.floor)
    (hb : A.program.Balanced) (hp : A.program.Priced (localWork c j) (localCalls c j)) :
    Query.Within (fun z => z.val.measure) f A.expand (limits c.aggregate j) :=
  Query.reindex_within Execution.widen f (bits := fun z => z.val.measure)
    (run_price A _ models est hb hp)

abbrev Dispatch (S : Core t hd k) (e : ℕ) (table : Rules) :=
  ∀ {j : Internal d} (R : Frame j), R.Exact → 0 < R.taskMass → Handlers R S e table

variable (S : Core t hd k) (h : Bounds t e table q) (T : ConfinedEquations hd k q)
    (D : Dispatch S e table)

def residual : Ordinary.Exact.Residual t.rules.aggregate d hd where
  expand _ F he hh :=
    let hm := F.unfinished_mass hd hh.unfinished
    (execution S h T (D F he hm) he hm).expand

theorem residual_correct : (residual S h T D).Correct :=
  fun _ F he hh f =>
    let hm := F.unfinished_mass hd hh.unfinished
    let L := D F he hm
    (execution S h T L he hm).expand_correct f (program_correct S h T L)

theorem residual_priced (j : Internal d) (F : Frame j) (he : F.Exact)
    (hh : F.Hard hd t.rules.aggregate) (f : ∀ z : F.Request t.rules.aggregate, z.val.Reply) :
    Query.Within (fun z => z.val.measure) f ((residual S h T D).expand j F he hh)
      (limits t.rules.aggregate j) :=
  let hm := F.unfinished_mass hd hh.unfinished
  let L := D F he hm
  expand_price (execution S h T L he hm) f S.models S.estimates
    (program_balanced S h T L) (program_priced S h T L)

end GI.Faithful.Ordinary.Frame.Enumeration

namespace GI.Faithful.Ordinary.Frame.Enumeration

open GI.Bound

variable {d k e : ℕ} {hd : 5 ≤ d} {t : Raised.Plan} {table q c : Rules}

theorem linear_work (hd : 5 ≤ d) (c : Rules) (b : ℕ) (j : Internal d) :
    (Internal.linearPrice b).eval (Scales.mk d).F j.measure +
      ((returnPrice b).eval (Scales.mk d).F j.measure + localWork c j) ≤
    localWork (c.withLinear b) j := by
  have hn := (by decide : 2 ≤ 16).trans j.min_measure
  have ht := GI.Enumeration.work_pos d
  apply le_trans _ (Monomial.plus_eval _ _ ht hn)
  apply Nat.add_le_add (GI.Enumeration.old_eval_le hd _ _)
  apply le_trans _ (Monomial.plus_eval _ _ ht hn)
  exact Nat.add_le_add (GI.Enumeration.old_eval_le hd _ _) le_rfl

theorem lower_priced (A : Ordinary.Exact.Residual c d hd) (b : ℕ)
    (ha : ∀ (j : Internal d) (F : Frame j) (he : F.Exact) (h : F.Hard hd c)
      (f : ∀ z : F.Request c, z.val.Reply),
      Query.Within (fun z => z.val.measure) f (A.expand j F he h) (limits c j))
    (j : Internal d) (F : Frame j) (he : F.Exact)
    (f : ∀ z : F.Request (c.withLinear b), z.val.Reply) :
    Query.Within (fun z => z.val.measure) f ((A.lower b).expand j F he)
      (limits (c.withLinear b) j) := by
  refine ⟨?_,?_,fun z _ => z.property.bits⟩
  · apply le_trans _ (linear_work hd c b j)
    dsimp only [Ordinary.Exact.Residual.lower,Query.localCost]
    apply Nat.add_le_add (j.tryLinear_price hd b)
    split
    · exact Nat.zero_le _
    split
    · exact (F.send_price hd b _ f).trans (Nat.le_add_right _ _)
    · rename_i hh hn
      let h : F.Hard hd c := ⟨j.obstructed hd hh,hn⟩
      dsimp only [Query.localCost]
      apply Nat.add_le_add _ (Query.reindex_within (c.widen b j F) f
        (bits := fun z => z.val.measure) (ha j F he h (fun z => f (c.widen b j F z)))).1
      exact (F.actualFee_bound hd b (Nat.zero_le _)).trans
        ((Nat.le_add_right _ _).trans (Monomial.plus_eval _ _ (Scales.mk d).F_pos
          ((by decide : 2 ≤ 16).trans j.min_measure)))
  · dsimp only [Ordinary.Exact.Residual.lower,Query.requests]
    split
    · exact Nat.zero_le _
    split
    · exact c.prices.calls.pos (Scales.mk d).P_pos ((by decide : 1 ≤ 16).trans j.min_measure)
    · rename_i hh hn
      let h : F.Hard hd c := ⟨j.obstructed hd hh,hn⟩
      dsimp only [Query.requests]
      exact (Query.reindex_within (c.widen b j F) f (bits := fun z => z.val.measure)
        (ha j F he h (fun z => f (c.widen b j F z)))).2.1

variable (S : Core t hd k) (h : Bounds t e table q) (T : ConfinedEquations hd k q)
    (D : Dispatch S e table)

def solver : Ordinary.Exact.Solver (t.rules.aggregate.withLinear t.rates.operation) d :=
  (residual S h T D).lower t.rates.operation

theorem solver_correct : (solver S h T D).Correct :=
  (residual S h T D).lower_correct t.rates.operation (residual_correct S h T D)

theorem solver_priced : GI.Enumeration.Exact.Priced (solver S h T D) :=
  fun j F he f =>
    lower_priced (residual S h T D) t.rates.operation (residual_priced S h T D) j F he f

end GI.Faithful.Ordinary.Frame.Enumeration
