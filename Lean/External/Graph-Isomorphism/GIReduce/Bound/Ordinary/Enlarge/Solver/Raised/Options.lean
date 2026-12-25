module

public import GIReduce.Bound.Ordinary.Enlarge.Solver.Raised.Budget

@[expose] public section

/-!
# Focused matching with a nontrivial descendant top

The index bound uses the actual top, separately from the local
row actions. The latter are charged to the original maximum
local logarithm, which is monotone under passage to sections.
-/

namespace GI.Faithful.Ordinary.Frame

open GI.Simple GI.Bound GI.Tasks GI.Height GI.Faithful.Linked

variable {d a e : ℕ} {j u : Internal d} {R : Frame j} {F : Frame u}
    {p : Monomial} {r : Tables.Rates} {c : Rules}

namespace Raised

open GI.Faithful.Ordinary.Frame.Stage

variable {b : Bool}
variable (s : F.Stage b) (w : GeneratorCoset (u.cover.group × u.cover.group))
    (ord : ExceptionalOrder.{0} d a) (h : R.Raised F p e)
    (U : Budget a p e r c j)

include h U ord

theorem local_support {q : Monomial} (hs : Matching.Support c r q j)
    (hy : (Matching.base r q).eval (Scales.mk d).P (Nat.clog 2 j.measure+1) ≤
      (triplePrice (width a p) (Matching.base r)).eval (Scales.mk d).P
        (Nat.clog 2 j.measure+1)) :
    Input.Focus.Support R c r q (s.largest w) := by
  have hb : maxRow F a ≤ maxRow R a := Nat.mul_le_mul_left _ h.localOrder
  refine ⟨hs.bits,?_⟩
  apply le_trans _ (Nat.mul_le_mul_left (R.maxLog+1) U.capacity)
  rw [Nat.mul_add]
  exact Nat.add_le_add ((Nat.mul_le_mul_left _ ((s.largest_le w ord).trans hb)).trans
    (copies_bound R a)) (hy.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)))

omit ord in
theorem small (hz : R.topLog = 0) :
    Nat.clog 2 (Nat.card (s.source w).Q) ≤ (d+2+Nat.clog 2 j.measure)^c.index :=
  (s.source w).top_order.trans ((h.initial hz).trans
    (Nat.pow_le_pow_right ((by decide : 0 < 2).trans_le (CurrentTop.parameter_min _ _)) U.index))

theorem options : (s.diagonal w).FocusOptions R c r (width a p) (s.largest w) := by
  let g := Matching.base r
  let x := width a p
  let y := Input.cube x
  let z := Input.cube y
  have hy := triple_le (g x) (g y) (g z) (Scales.mk d).P_pos (Frame.log_pos j)
  refine ⟨U.support,U.more,U.further,
    local_support s w ord h U U.more ((Nat.le_add_left _ _).trans ((Nat.le_add_right _ _).trans hy)),
    local_support s w ord h U U.further ((Nat.le_add_left _ _).trans hy),
    ?_,((s.left w).pairNumbered (s.right w)).classBound,s.row_le w,?_,?_⟩
  · rw [width,Monomial.substitute_eval]
    exact (s.width w ord).trans ((inputPower a).mono_size _ h.measure)
  · exact small s w h U
  exact (s.actual_le w ord).trans ((s.cost_le w ord).trans
    ((h.transfer (reserve a)).trans (Nat.mul_le_mul_left _ U.room)))

end Raised

end GI.Faithful.Ordinary.Frame
