module

public import GIMachine.First.Affine.Chart.Locate.Frame

@[expose] public section

/-!
# Invariance and termination of candidate descent

A proper descent decreases the natural degree bound by one and
keeps the encoded answer unchanged. After the original number of
steps the group order fits the explicit listing cap.
-/

noncomputable section

namespace GI.RAM.First.Affine.Chart.Locate.Frame

open GI.Service GI.Tables.Fixed GI.Tables.Fixed.Recognition

variable (f : Frame)

theorem child_answer (h : f.Big) : (f.child h).answer = f.answer := by
  obtain ⟨v,s,hs,d,hm⟩ := f
  cases d with
  | zero =>
    obtain ⟨_,_,_,h,h',_⟩ := hm
    omega
  | succ k =>
    have : Nontrivial v.G := hm.nontrivial
    dsimp only [Big,t] at h
    conv_rhs =>
      rw [answer,candidates]
      dsimp only
      rw [dite_eq_left h]
    rw [Step.restore]
    dsimp only
    rw [List.map_map]
    rfl

theorem advance_answer : f.advance.answer = f.answer := by
  rw [advance]
  split
  · exact f.child_answer ‹_›
  · rfl

theorem answer_eq (h : ¬ f.Big) : f.answer =
    (Codec.permutation f.v.n).list.put
      ((Numbering.elements f.s (f.v.D.order f.s)).map f.v.act) := by
  obtain ⟨v,s,hs,d,hm⟩ := f
  cases d with
  | zero =>
    obtain ⟨_,_,_,h,h',_⟩ := hm
    omega
  | succ k =>
    dsimp only [Big,t] at h
    rw [answer,candidates]
    dsimp only
    rw [dite_eq_right h]

theorem order_bound (h : ¬ f.Big) :
    f.v.D.order f.s ≤ listingBound f.d f.v.n := by
  have hm := affordable f.v.D f.s f.hs f.hm (le_of_not_gt h)
  rw [listed_length f.v.D f.s f.hs,← order_eq f.v.D f.s f.hs,f.v.size] at hm
  exact hm

theorem settled (k : ℕ) (h : f.d ≤ k) : ¬(advance^[k] f).Big := by
  induction k generalizing f with
  | zero => exact False.elim (f.positive.not_ge h)
  | succ k ih =>
    by_cases hl : f.Big
    · rw [Function.iterate_succ_apply,advance,dite_eq_left hl]
      exact ih _ (Nat.sub_le_iff_le_add.mpr h)
    · have he : f.advance = f := by rw [advance,dite_eq_right hl]
      rw [Function.iterate_fixed he]
      exact hl

theorem restored (k : ℕ) : (advance^[k] f).answer = f.answer := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply',advance_answer,ih]

end GI.RAM.First.Affine.Chart.Locate.Frame
