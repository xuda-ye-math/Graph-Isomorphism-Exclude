module

public import GIReduce.Bound.Ordinary.Enlarge.Dispatch.Sum

@[expose] public section

/-!
# Uniform polynomials for the projected S2 step

All nonrecursive costs are functions of the fixed rates, the
exceptional-order exponent, the parameter scales and the measure
of the original request. Each surviving task is paid separately.
-/

namespace GI.Faithful.Ordinary.Frame.Stage

open GI.Simple GI.Bound GI.Height GI.Faithful.Linked

variable {d a : ℕ} {j : Internal d} {F : Frame j} {b : Bool} (s : F.Stage b)
    (w : GeneratorCoset (j.cover.group × j.cover.group)) (ord : ExceptionalOrder.{0} d a)

variable (hd : 5 ≤ d) {r : Tables.Rates} {c : Rules}
    (T : Tables.Reduction r d) (U : Resources a r c j)

variable (recursiveCalls : ∀ q : s.Child w hd,
      Query (fun y : F.Request c => y.val.Reply) q.val.Reply)
    (f : ∀ y : F.Request c, y.val.Reply)

def rowsWork (a : ℕ) (r : Tables.Rates) : Monomial :=
  (((Monomial.mk 0 1).product (feePower a r.operation)).plus
    (Paired.work r (inputPower a))).plus
    ((Monomial.mk 0 1).product (exitWork a r.operation))

def rowsCalls (a : ℕ) (r : Tables.Rates) : Monomial :=
  (Input.linkedCalls r (inputPower a)).plus ⟨0,1⟩

theorem local_work (a : ℕ) (r : Tables.Rates) (j : Internal d) :
    4 * fee j a r.operation + (Paired.work r (inputPower a)).eval (Scales.mk d).F j.measure +
      2 * (exitWork a r.operation).eval (Scales.mk d).F j.measure ≤
      (rowsWork a r).eval (Scales.mk d).F j.measure := by
  have h := (by decide : 2 ≤ 16).trans j.min_measure
  have h4 := (by decide : 4 ≤ 16).trans j.min_measure
  have p := (Scales.mk d).F_pos
  apply le_trans _ (Monomial.plus_eval _ _ p h)
  apply Nat.add_le_add
  · apply le_trans _ (Monomial.plus_eval _ _ p h)
    rw [Monomial.product_eval,show (Monomial.mk 0 1).eval (Scales.mk d).F j.measure = j.measure by
      simp [Monomial.eval]]
    exact Nat.add_le_add_right (Nat.mul_le_mul_right _ h4) _
  rw [Monomial.product_eval,show (Monomial.mk 0 1).eval (Scales.mk d).F j.measure = j.measure by
    simp [Monomial.eval]]
  exact Nat.mul_le_mul_right _ h

theorem local_calls (a : ℕ) (r : Tables.Rates) (j : Internal d) :
    (Input.linkedCalls r (inputPower a)).eval (Scales.mk d).P j.measure + 2 ≤
      (rowsCalls a r).eval (Scales.mk d).P j.measure := by
  have h := (by decide : 2 ≤ 16).trans j.min_measure
  apply le_trans _ (Monomial.plus_eval _ _ (Scales.mk d).P_pos h)
  exact Nat.add_le_add_left (by simpa [Monomial.eval] using h) _

theorem rows_bound (hp : T.Priced) :
    (s.rowsQuery w ord hd T U recursiveCalls).localCost f ≤
      (rowsWork a r).eval (Scales.mk d).F j.measure +
        ((s.callbacks w ord hd T U recursiveCalls f).map (fun q => (recursiveCalls q).localCost f)).sum ∧
    ((s.rowsQuery w ord hd T U recursiveCalls).requests f).length ≤
      (rowsCalls a r).eval (Scales.mk d).P j.measure +
        ((s.callbacks w ord hd T U recursiveCalls f).map (fun q => ((recursiveCalls q).requests f).length)).sum := by
  obtain ⟨hw,hc⟩ := s.rows_sum w ord hd T U recursiveCalls f hp
  exact ⟨hw.trans (Nat.add_le_add_right (local_work a r j) _),
    hc.trans (Nat.add_le_add_right (local_calls a r j) _)⟩

end GI.Faithful.Ordinary.Frame.Stage
