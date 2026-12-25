module

public import GIReduce.Abelian.Preliminary.Quartic.Marks.Price.Options
public import GIReduce.Vector.Homogeneous.Quartic.Enlarged.Budget

@[expose] public section

/-!
# A complete panel priced at the original mixed domain

A preliminary reached from a split has no intermediate ordinary
frame. The original frame controls the width of one marked fiber,
while the mixed domain controls the number of fibers and the new
top degree. These bounds need no profile of a later ordinary return.
-/

namespace GI.Faithful.Linked.Panel

open GI.Bound GI.Simple GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
  GI.Faithful.Ordinary.Frame.Stage GI.Tables.Size

variable {d a s k w L : ℕ} {j : Internal d} {R : Frame j}

theorem reached_degree (ha : 126 ≤ a) (hl : j.measure ≤ L) (hk : k ≤ L^(13*12))
    (hw : w ≤ (R.maxLog + 1) * (Scales.mk d).P^(33+a)) :
    k ≤ (degreePower a).eval (Scales.mk d).P L ∧
    k*w ≤ (degreePower a).eval (Scales.mk d).P L := by
  have h₂ := (by decide : 2 ≤ 16).trans (j.min_measure.trans hl)
  have hf : R.maxLog+1 ≤ L^3 :=
    plus h₂ (R.maxLog_measure.trans (Nat.pow_le_pow_left hl 2)) (one (by omega))
  rw [degree_eval,mul_pow,show sparseExponent a 0 = 33+a by simp [sparseExponent]]
  refine ⟨hk.trans ((Nat.pow_le_pow_right (by omega) (by omega : 13*12 ≤ 33+a)).trans
    (Nat.le_mul_of_pos_left _ (pow_pos (Scales.mk d).P_pos _))),?_⟩
  apply (Nat.mul_le_mul hk (hw.trans (Nat.mul_le_mul_right _ hf))).trans
  rw [← Nat.mul_assoc,← pow_add,Nat.mul_comm]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))

variable {G H Q : Type} [Group G] [Group H] [Group Q] {D : Window Q k (k*w)}
    (P : Panel D G) (B : Panel D H) (M : Numbered d (s+k*w) G)
    (N : Numbered d (s+k*w) H) (U : Numbered d s Q)

theorem reached_width (ha : 126 ≤ a) (hl : j.measure ≤ L) (hs : s ≤ L)
    (hk : k ≤ L^(13*12)) (hw : w ≤ (R.maxLog + 1) * (Scales.mk d).P^(33+a)) :
    (P.paired B M N U).width ≤ (inputPower a).eval (Scales.mk d).P L := by
  obtain ⟨hc,hn⟩ := reached_degree ha hl hk hw
  have lo : L ≤ (degreePower a).eval (Scales.mk d).P L := by
    rw [degree_eval]
    exact (Nat.le_mul_of_pos_left _ (Scales.mk d).P_pos).trans
      (Nat.le_self_pow (by unfold sparseExponent; omega) _)
  have h16 := j.min_measure.trans (hl.trans lo)
  have h₂ := (by decide : 2 ≤ 16).trans h16
  have h₁ := one ((by decide : 1 ≤ 16).trans h16)
  have hb := hs.trans lo
  have hsum := plus h₂ (one hb) (one hn)
  have hm := plus h₂ hsum hsum
  have hg := ((M.product N).subgroup _ _ (P.listPairs_eq B M N U)).reduced_bound
  have hd := Nat.pow_le_pow_left hm 2
  rw [← pow_mul] at hd
  rw [inputPower,Monomial.substitute_eval,Monomial.eval,pow_zero,one_mul]
  apply ((P.paired B M N U).diagonal 1 1).width_le
  · exact h16.trans (Nat.le_self_pow (by decide) _)
  · exact up h₂ (plus h₂ hm h₁) (by decide)
  · exact up h₂ (plus h₂ (one hb) h₁) (by decide)
  · exact up h₂ (plus h₂ (one hc) h₁) (by decide)
  · exact up h₂ (plus h₂ (mul (one hn) (one hn)) h₁) (by decide)
  · exact up h₂ (hg.trans hd) (by decide)
  exact up h₂ (U.reduced_bound.trans (Nat.pow_le_pow_left hb 2)) (by decide)

end GI.Faithful.Linked.Panel
