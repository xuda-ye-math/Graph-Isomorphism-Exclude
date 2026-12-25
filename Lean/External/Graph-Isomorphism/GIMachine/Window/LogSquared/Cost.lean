module

public import GIMachine.Window.LogSquared.Unary
public import GITheory.Bound.LogSquared.Domain

@[expose] public section

/-!
# Uniform cost after serialization, simulation and two port transfers
-/

namespace GI.Faithful.Window.HJ
open Machine.ValueEntry LogSquaredBudget

def portLimit (n : ℕ) := 210*(n+2)^4

theorem reply_weight {q : Task} {v : Cited.Val} (h : readout q v) :
    v.wt ≤ portLimit q.n := by
  obtain ⟨r,rfl,_,hl⟩ := h
  unfold portLimit
  cases r with
  | none =>
    rw [wire,Lang.wt_list_nil]
    have := Nat.one_le_pow 4 (q.n+2) (by omega)
    omega
  | some z =>
    rw [wire]
    refine (Lang.wt_list2_le _ _).trans ?_
    linarith [group_weight _ (hl z rfl), Lang.wt_encPerm_le (q.shift⁻¹ * z.rep⁻¹),
      Nat.zero_le q.n, Nat.zero_le (q.n^2), Nat.zero_le (q.n^3), Nat.zero_le (q.n^4)]

theorem limit_lower (n : ℕ) : n+6 ≤ portLimit n := by
  have := Nat.le_self_pow (by decide : 4 ≠ 0) (n+2)
  unfold portLimit
  omega

theorem message_bound {n : ℕ} {v : Cited.Val} (h : Small (n+6) v) (hw : v.wt ≤ portLimit n) :
    (message v).length ≤ LogSquaredBudget 0 40 n n := by
  have hn := limit_lower n
  refine (h.bound hw hn).trans ?_
  have hp : portLimit n ≤ (n+2)^12 := by
    rw [show (12:ℕ) = 8+4 from rfl,pow_add]
    exact Nat.mul_le_mul_right _ ((by decide : 210 ≤ 2^8).trans (Nat.pow_le_pow_left (by omega) _))
  have hh : 2*portLimit n+1 ≤ (n+2)^28 := by
    rw [show (28:ℕ) = 12+16 from rfl,pow_add]
    exact le_trans (by omega : 2*portLimit n+1 ≤ (n+2)^12 * 3)
      (Nat.mul_le_mul_left _ ((by decide : 3 ≤ 2^16).trans (Nat.pow_le_pow_left (by omega) _)))
  simpa only [LogSquaredBudget,zero_mul,pow_zero,one_mul,←pow_add] using Nat.mul_le_mul hp hh

theorem local_price (a b e A B : ℕ) :
    ∃ C D, ∀ (q : Task) (s : List (Perm q.n)) (w : Cited.Val) (t T : ℕ),
      Prepared q s → readout q w → t ≤ LogSquaredBudget a b q.n q.n →
      let v := request q s
      T ≤ 200*((message v).length+1)^2 +
        (403 * (t + Machine.len (v.size+1) + 2)^e + 2 * Machine.len (v.size+1) + 20) +
        500*(v.size+1+w.size+1+(message w).length+1)^2 + 3 →
      A * (T+(message v).length+(message w).length+2)^B ≤ LogSquaredBudget C D q.n q.n := by
  refine' ⟨_,_,?_⟩
  rotate_left 2
  intro q s w t T hs hw ht v hT
  have hv : (message v).length ≤ LogSquaredBudget 0 40 q.n q.n :=
    message_bound (small_request q s) (request_weight hs)
  have hout : (message w).length ≤ LogSquaredBudget 0 40 q.n q.n := by
    have hwt := reply_weight hw
    obtain ⟨r,rfl,_⟩ := hw
    exact message_bound (small_reply _) hwt
  have h₁ := (size_message v).trans hv
  have h₂ := (size_message w).trans hout
  have hc := fun x => constant x q.n q.n
  have hi := sum h₁ (hc 1)
  have hlen := (Machine.len_le_self _).trans hi
  have hread := product (hc 200) (power (sum hv (hc 1)) 2)
  have hcall := sum (sum (product (hc 403) (power (sum (sum ht hlen) (hc 2)) e))
    (product (hc 2) hlen)) (hc 20)
  have hwrite := product (hc 500)
    (power (sum (sum (sum (sum hi h₂) (hc 1)) hout) (hc 1)) 2)
  have htime := hT.trans (sum (sum (sum hread hcall) hwrite) (hc 3))
  exact product (hc A) (power (sum (sum (sum htime hv) hout) (hc 2)) B)

end GI.Faithful.Window.HJ
