module

public import GIReduce.Bound.Ordinary.Enlarge.Room

@[expose] public section

/-!
# A simultaneous rule for all three matching scales

A single rule gives the required length, auxiliary and ambient
allowances. The index exponent and the total budgets for work
and calls are free parameters for the outer recursion.
-/

namespace GI.Faithful.Ordinary.Frame.Stage

open GI.Simple GI.Bound GI.Height GI.Faithful.Linked

variable {d a : ℕ} {j : Internal d} {F : Frame j} {b : Bool} (s : F.Stage b)
    (w : GeneratorCoset (j.cover.group × j.cover.group)) (ord : ExceptionalOrder.{0} d a)

def triple (p q t : Monomial) := (p.plus q).plus t

theorem triple_le (p q t : Monomial) {D N : ℕ} (hd : 0 < D) (hn : 2 ≤ N) :
    p.eval D N + q.eval D N + t.eval D N ≤ (triple p q t).eval D N :=
  (Nat.add_le_add_right (Monomial.plus_eval _ _ hd hn) _).trans (Monomial.plus_eval _ _ hd hn)

def powers (a : ℕ) (f : Monomial → Monomial) :=
  triple (f (inputPower a)) (f (Input.cube (inputPower a)))
    (f (Input.cube (Input.cube (inputPower a))))

def budget (a : ℕ) (r : Tables.Rates) (work calls : Monomial) (index : ℕ) : Rules where
  prices := ⟨work,calls,powers a (Matching.bits r)⟩
  ambient := reserve a
  base := powers a (Matching.base r)
  index := index

structure Board (a : ℕ) (r : Tables.Rates) (c : Rules) (j : Internal d) : Prop where
  support : Matching.Support c r (inputPower a) j
  more : Matching.Support c r (Input.cube (inputPower a)) j
  further : Matching.Support c r (Input.cube (Input.cube (inputPower a))) j
  reserve_le : (reserve a).eval (Scales.mk d).P (Nat.clog 2 j.measure + 1) ≤
    c.ambient.eval (Scales.mk d).P (Nat.clog 2 j.measure + 1)

theorem budget_board (a : ℕ) (r : Tables.Rates) (work calls : Monomial) (index : ℕ) (j : Internal d) :
    Board a r (budget a r work calls index) j := by
  let f := Matching.bits r
  let g := Matching.base r
  let p := inputPower a
  let t := Input.cube p
  let v := Input.cube t
  have hx := triple_le (f p) (f t) (f v) (Scales.mk d).P_pos
    ((by decide : 2 ≤ 16).trans j.min_measure)
  have hy := triple_le (g p) (g t) (g v) (Scales.mk d).P_pos (Frame.log_pos j)
  exact ⟨⟨(Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans hx),
    (Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans hy)⟩,
    ⟨(Nat.le_add_left _ _).trans ((Nat.le_add_right _ _).trans hx),
    (Nat.le_add_left _ _).trans ((Nat.le_add_right _ _).trans hy)⟩,
    ⟨(Nat.le_add_left _ _).trans hx,(Nat.le_add_left _ _).trans hy⟩,le_rfl⟩

def Admitted (a : ℕ) (c : Rules) :=
  F.topLog = 0 → s.cost w a ≤ (d+2+Nat.clog 2 j.measure)^c.index

theorem admitted_of_top (a : ℕ) (c : Rules) (ht : F.topLog ≠ 0) :
    s.Admitted w a c := fun h => False.elim (ht h)

include ord in
theorem limits {r : Tables.Rates} {c : Rules} (U : Board a r c j) (hi : s.Admitted w a c) :
    (s.diagonal w).Limits F c r (inputPower a) (maxRow F a) :=
  ⟨U.support,U.more,U.further,s.width w ord,(s.left w).side_bounded (s.right w),s.row_size w ord,
    (s.cost_le w ord).trans (Nat.mul_le_mul_left _ U.reserve_le),hi⟩

end GI.Faithful.Ordinary.Frame.Stage
