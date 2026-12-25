module

public import GIReduce.Bound.Ordinary.Enlarge.Quartic.Schedule
public import GIReduce.Bound.Quartic.Exact.Frames

@[expose] public section

/-!
# The exact ordinary solver at quartic cost

The initial linear test and the one-query exit keep their original
prices. If both fail, the positive residual task enters the mixed
recursion. The interface for the two structural passes is obtained
by widening the final request bounds once.
-/

noncomputable section

namespace GI.Faithful.Ordinary.Frame.Quartic

open GI.Bound

variable {d k e : ℕ} {hd : 5 ≤ d} {t : Raised.Plan} {table q c : Rules}

theorem linear_work (hd : 5 ≤ d) (c : Rules) (b : ℕ) (j : Internal d) :
    (Internal.linearPrice b).eval (Scales.mk d).F j.measure +
      ((returnPrice b).eval (Scales.mk d).F j.measure + localWork c j) ≤
    localWork (c.withLinear b) j := by
  have hn := (by decide : 2 ≤ 16).trans j.min_measure
  have ht := GI.Quartic.work_pos d
  apply le_trans _ (Monomial.plus_eval _ _ ht hn)
  apply Nat.add_le_add (GI.Quartic.old_eval_le hd _ _)
  apply le_trans _ (Monomial.plus_eval _ _ ht hn)
  exact Nat.add_le_add (GI.Quartic.old_eval_le hd _ _) le_rfl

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

theorem solver_priced : GI.Quartic.Exact.Priced (solver S h T D) :=
  fun j F he f => export_price hd f _
    (lower_priced (residual S h T D) t.rates.operation (residual_priced S h T D) j F he f)

end GI.Faithful.Ordinary.Frame.Quartic
