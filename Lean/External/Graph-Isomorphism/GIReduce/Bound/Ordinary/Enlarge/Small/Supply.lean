module

public import GIReduce.Bound.Ordinary.Enlarge.Small.Dispatch
public import GIReduce.Bound.Ordinary.Enlarge.Dialogue

@[expose] public section

/-!
# A uniform S2 allowance with no index test on the parent

Add an explicit budget for four row copies to the local degree.
The first scale still pays for the global table. The next two
scales admit either a top-only or a local-only interpretation.
-/

namespace GI.Faithful.Ordinary.Frame.Stage

open GI.Simple GI.Bound GI.Height GI.Faithful.Linked

variable {d a : ℕ} {j : Internal d} {F : Frame j} {b : Bool} (s : F.Stage b)
    (w : GeneratorCoset (j.cover.group × j.cover.group)) (ord : ExceptionalOrder.{0} d a)

def copies (a : ℕ) : Monomial := ⟨sparseExponent a 0 + 2,0⟩

def layerRules (a : ℕ) (r : Tables.Rates) (work calls : Monomial) (index : ℕ) : Rules :=
  { budget a r work calls index with
    base := (copies a).plus (powers a (Matching.base r)) }

structure Supply (a : ℕ) (r : Tables.Rates) (c : Rules) (j : Internal d) : Prop
    extends Board a r c j where
  capacity : (copies a).eval (Scales.mk d).P (Nat.clog 2 j.measure+1) +
      (powers a (Matching.base r)).eval (Scales.mk d).P (Nat.clog 2 j.measure+1) ≤
    c.base.eval (Scales.mk d).P (Nat.clog 2 j.measure+1)

theorem supply (a : ℕ) (r : Tables.Rates) (work calls : Monomial) (index : ℕ) (j : Internal d) :
    Supply a r (layerRules a r work calls index) j := by
  let c := budget a r work calls index
  have h := budget_board a r work calls index j
  have h1 := Monomial.plus_eval (copies a) c.base (Scales.mk d).P_pos (Frame.log_pos j)
  have h2 := (Nat.le_add_left _ _).trans h1
  exact ⟨⟨⟨h.support.bits,h.support.degree.trans h2⟩,
    ⟨h.more.bits,h.more.degree.trans h2⟩,⟨h.further.bits,h.further.degree.trans h2⟩,
    h.reserve_le⟩,h1⟩

theorem copies_bound (F : Frame j) (a : ℕ) :
    4 * maxRow F a ≤ (F.maxLog+1) * (copies a).eval (Scales.mk d).P (Nat.clog 2 j.measure+1) := by
  have hd : 4 ≤ (Scales.mk d).P^2 :=
    Nat.pow_le_pow_left (Scales.mk d).two_le_P 2
  simp only [maxRow,copies,Monomial.eval,pow_add,pow_zero,mul_one]
  apply (Nat.mul_le_mul hd
    (Nat.mul_le_mul_left ((Scales.mk d).P ^ sparseExponent a 0) (Nat.le_succ F.maxLog))).trans
  exact le_of_eq (by ac_rfl)

variable {r : Tables.Rates} {c : Rules} (U : Supply a r c j)

include U ord in
theorem local_support {p : Monomial} (hs : Matching.Support c r p j)
    (h : (Matching.base r p).eval (Scales.mk d).P (Nat.clog 2 j.measure+1) ≤
      (powers a (Matching.base r)).eval (Scales.mk d).P (Nat.clog 2 j.measure+1)) :
    Input.Focus.Support F c r p (s.largest w) := by
  refine ⟨hs.bits,?_⟩
  apply le_trans _ (Nat.mul_le_mul_left (F.maxLog+1) U.capacity)
  rw [Nat.mul_add]
  exact Nat.add_le_add ((Nat.mul_le_mul_left _ (s.largest_le w ord)).trans (copies_bound F a))
    (h.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)))

include U ord in
theorem options : (s.diagonal w).Options F c r (inputPower a) (s.largest w) := by
  let f := Matching.base r
  let p := inputPower a
  let t := Input.cube p
  let v := Input.cube t
  have h := triple_le (f p) (f t) (f v) (Scales.mk d).P_pos (Frame.log_pos j)
  exact ⟨U.support,U.more,U.further,
    s.local_support w ord U U.more ((Nat.le_add_left _ _).trans ((Nat.le_add_right _ _).trans h)),
    s.local_support w ord U U.further ((Nat.le_add_left _ _).trans h),
    s.width w ord,((s.left w).pairNumbered (s.right w)).classBound,s.row_le w,
    (s.source w).top_order,
    (s.actual_le w ord).trans ((s.cost_le w ord).trans (Nat.mul_le_mul_left _ U.reserve_le))⟩

end GI.Faithful.Ordinary.Frame.Stage
