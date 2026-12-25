module

public import GIReduce.Bound.Height.Paired.Displayed

@[expose] public section

/-!
# Focused matching for a projected paired system

Read the maximum row size from the incidence table. The top bound
alone pays the small-index condition. The row contributions use the
local-degree and ambient allowances of the raised frame.
-/

namespace GI.Faithful.Linked.Paired

open GI.Bound GI.Simple GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
  GI.Faithful.Ordinary.Frame.Stage

variable {G Q : Type} [Group G] [Group Q] {d m s k n a e : ℕ}
    (x : Paired d m s k n G Q) {j u : Internal d} {R : Frame j} {F : Frame u}
    {p : Monomial} {r : Tables.Rates} {c : Rules}

def rowSize (i : Fin k) := (Finset.univ.filter (fun t => x.incidence i t = true)).card

theorem rowSize_eq (i : Fin k) : x.rowSize i = Nat.card (x.B.fiber i) := by
  classical
  change _ = Nat.card {t // t ∈ x.B.fiber i}
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype,rowSize]
  exact congrArg Finset.card (Finset.filter_congr (fun t _ => x.incidence_eq i t))

def measured := Finset.univ.sup x.rowSize

theorem rowSize_le (i : Fin k) : Nat.card (x.B.fiber i) ≤ x.measured :=
  (x.rowSize_eq i).ge.trans (Finset.le_sup (f := x.rowSize) (Finset.mem_univ _))

variable (ord : ExceptionalOrder.{0} d a) (scope : R.Raised F p e)
    (U : Raised.Budget a p e r c j) (data : x.Displayed F a)

include data in
theorem measured_le : x.measured ≤ maxRow F a :=
  Finset.sup_le fun i _ => (x.rowSize_eq i).le.trans (data.rows i)

include ord data in
theorem display_cost :
    Nat.clog 2 (Nat.card Q) + x.measured * Nat.clog 2 (n*n) +
      x.measured * Nat.clog 2 (n*n) ≤
      F.scale * (reserve a).eval (Scales.mk d).P (Nat.clog 2 u.measure + 1) := by
  have top := data.top.trans (show F.topLog ≤ F.scale by unfold Frame.scale; omega)
  have hr := (Nat.mul_le_mul (x.measured_le data)
    (Nat.clog_mono_right 2 (Nat.mul_le_mul data.marks data.marks))).trans
      (row_cost (F := F) (b := true) ord)
  have h1 := Monomial.plus_eval (Monomial.mk 0 0) (rowPower a) (Scales.mk d).P_pos
    (Frame.log_pos u)
  have h2 := Monomial.plus_eval ((Monomial.mk 0 0).plus (rowPower a)) (rowPower a)
    (Scales.mk d).P_pos (Frame.log_pos u)
  apply le_trans _ (Nat.mul_le_mul_left F.scale ((Nat.add_le_add_right h1 _).trans h2))
  rw [Nat.mul_add,Nat.mul_add,show (Monomial.mk 0 0).eval (Scales.mk d).P (Nat.clog 2 u.measure+1)
      = 1 by simp [Monomial.eval],mul_one]
  exact Nat.add_le_add (Nat.add_le_add top hr) hr

include scope U data in
theorem display_local {q : Monomial} (hs : Matching.Support c r q j)
    (hy : (Matching.base r q).eval (Scales.mk d).P (Nat.clog 2 j.measure+1) ≤
      (Raised.triplePrice (Raised.width a p) (Matching.base r)).eval (Scales.mk d).P
        (Nat.clog 2 j.measure+1)) :
    Input.Focus.Support R c r q x.measured := by
  have hb : maxRow F a ≤ maxRow R a := Nat.mul_le_mul_left _ scope.localOrder
  refine ⟨hs.bits,?_⟩
  apply le_trans _ (Nat.mul_le_mul_left (R.maxLog+1) U.capacity)
  rw [Nat.mul_add]
  exact Nat.add_le_add ((Nat.mul_le_mul_left _ ((x.measured_le data).trans hb)).trans
    (copies_bound R a)) (hy.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)))

include ord scope U data in
theorem display_options : x.FocusOptions R c r (Raised.width a p) x.measured := by
  let g := Matching.base r
  let m := Raised.width a p
  let y := Input.cube m
  let z := Input.cube y
  have hy := triple_le (g m) (g y) (g z) (Scales.mk d).P_pos (Frame.log_pos j)
  refine ⟨U.support,U.more,U.further,
    x.display_local scope U data U.more ((Nat.le_add_left _ _).trans ((Nat.le_add_right _ _).trans hy)),
    x.display_local scope U data U.further ((Nat.le_add_left _ _).trans hy),
    ?_,data.classBound,x.rowSize_le,?_,?_⟩
  · rw [Raised.width,Monomial.substitute_eval]
    exact data.width.trans ((inputPower a).mono_size _ scope.measure)
  · intro hz
    exact data.top.trans ((scope.initial hz).trans (Nat.pow_le_pow_right
      ((by decide : 0 < 2).trans_le (CurrentTop.parameter_min _ _)) U.index))
  exact (x.display_cost ord data).trans
    ((scope.transfer (reserve a)).trans (Nat.mul_le_mul_left _ U.room))

end GI.Faithful.Linked.Paired
