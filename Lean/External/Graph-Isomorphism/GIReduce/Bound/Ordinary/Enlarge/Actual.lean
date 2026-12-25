module

public import GIReduce.Bound.Ordinary.Enlarge.Budget

@[expose] public section

/-!
# The computable maximum fiber size

The algorithm uses the measured number of points in each row.
The larger structural order bound only occurs in the proof.
-/

namespace GI.Faithful.Ordinary.Frame.Stage

open GI.Simple GI.Bound GI.Height GI.Faithful.Linked

variable {d a : ℕ} {j : Internal d} {F : Frame j} {b : Bool} (s : F.Stage b)
    (w : GeneratorCoset (j.cover.group × j.cover.group)) (ord : ExceptionalOrder.{0} d a)

noncomputable def rowLength (i : (s.source w).Row b) :=
  (Finset.univ.filter (fun t => (s.source w).owner b t = i)).card

theorem rowLength_eq (i : (s.source w).Row b) :
    s.rowLength w i = Nat.card ((s.diagonal w).B.fiber i) := by
  change _ = Nat.card {t // (s.source w).owner b t = i}
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
  rfl

noncomputable def largest := Finset.univ.sup (s.rowLength w)

theorem row_le (i : (s.source w).Row b) :
    Nat.card ((s.diagonal w).B.fiber i) ≤ s.largest w :=
  (s.rowLength_eq w i).ge.trans (Finset.le_sup (f := s.rowLength w) (Finset.mem_univ _))

include ord in
theorem largest_le : s.largest w ≤ maxRow F a :=
  Finset.sup_le fun i _ => (s.rowLength_eq w i).le.trans (s.row_size w ord i)

noncomputable def actualCost :=
  let piece := s.largest w * Nat.clog 2 (F.markCount b * F.markCount b)
  Nat.clog 2 (Nat.card (s.source w).Q) + piece + piece

def Fits (c : Rules) :=
  F.topLog = 0 → s.actualCost w ≤ (d+2+Nat.clog 2 j.measure)^c.index

theorem fits_of_top (c : Rules) (ht : F.topLog ≠ 0) :
    s.Fits w c := fun h => False.elim (ht h)

include ord

theorem actual_le : s.actualCost w ≤ s.cost w a := by
  have h := Nat.mul_le_mul_right (Nat.clog 2 (F.markCount b * F.markCount b)) (s.largest_le w ord)
  exact Nat.add_le_add (Nat.add_le_add_left h _) h

theorem fits {c : Rules} (h : s.Admitted w a c) : s.Fits w c :=
  fun he => (s.actual_le w ord).trans (h he)

theorem usable {r : Tables.Rates} {c : Rules} (U : Board a r c j) (hi : s.Fits w c) :
    (s.diagonal w).Limits F c r (inputPower a) (s.largest w) :=
  ⟨U.support,U.more,U.further,s.width w ord,(s.left w).side_bounded (s.right w),s.row_le w,
    (s.actual_le w ord).trans ((s.cost_le w ord).trans (Nat.mul_le_mul_left _ U.reserve_le)),hi⟩

end GI.Faithful.Ordinary.Frame.Stage
