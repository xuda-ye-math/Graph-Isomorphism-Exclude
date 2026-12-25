module

public import GIReduce.Bound.LogSquared.Joined.Trial
public import GIReduce.Bound.LogSquared.Marks.Reset

@[expose] public section

/-!
# A polynomial bound for the late comparison data

The direct frame and its temporary duplicate use the same envelope.
The two side tests need no information about their current cosets.
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Joined
open GI.Bound GI.Faithful GI.Faithful.Ordinary GI.Faithful.Linked
open GI.Faithful.Ordinary.Frame GI.Faithful.Ordinary.Frame.Mixed
open Focused Track
variable {d w u N e a t work calls : ℕ} {j v : Internal d} {c : Rules}
    {R : Frame j} {F : Frame v} {G Q : Type} [Group G] [Group Q]

open GI.Tables.Size
variable {m l s k n : ℕ}

def room (j : Internal d) (e : ℕ) := ((d+2)*Cost.extent j e)^Marks.exponent

theorem ample (j : Internal d) (e : ℕ) :
    16 ≤ room j e ∧ 2*((d+2)*Cost.extent j e) ≤ room j e := by
  have h := j.min_measure.trans ((Cost.room j e).trans
    (Nat.le_mul_of_pos_left _ (by omega : 0 < d+2)))
  have h₂ := (by decide : 2 ≤ 16).trans h
  have h₃ := (mul (one h₂) (one (le_refl ((d+2)*Cost.extent j e)))).trans
    (Nat.pow_le_pow_right (by omega : 0 < (d+2)*Cost.extent j e)
      (show 1+1 ≤ Marks.exponent by unfold Marks.exponent; omega))
  exact ⟨h.trans ((Nat.le_mul_of_pos_left _ (by decide : 0 < 2)).trans h₃),h₃⟩

variable (main : GI.CFSG) (y : Track.Ticket R e) (entry : y.frame.Entry F)

include main entry in
theorem domains : F.degree ≤ room j e ∧ F.markCount true ≤ room j e := by
  have h := (ample j e).2
  constructor
  · exact entry.degree.trans (y.frame.degree_le.trans (y.job.degree_le_measure.trans
      ((Cost.extent_size main y).trans ((Nat.le_mul_of_pos_left _ (by omega : 0 < d+2)).trans
        ((Nat.le_mul_of_pos_left _ (by decide : 0 < 2)).trans h)))))
  apply (Marks.late_marks F).trans
  apply (Nat.mul_le_mul_left _ ((F.active_mass true).trans entry.mass)).trans
  rw [mul_left_comm]
  exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Cost.extent_mass main y))).trans h

theorem width (x : Paired d m s k n G Q) {B : ℕ} (h16 : 16 ≤ B)
    (hd : F.degree ≤ B) (hf : F.markCount true ≤ B)
    (hm : m ≤ 4 * (F.degree + F.markCount true)) (hs : s ≤ F.degree)
    (hk : k ≤ n) (hn : n ≤ F.markCount true)
    (hg : x.generators.length ≤ m^2) (hq : x.numbered.gens.length ≤ s^2) :
    x.width ≤ B^8 := by
  have h₂ := (by decide : 2 ≤ 16).trans h16
  have h₄ := (by decide : 4 ≤ 16).trans h16
  have h₁ := one ((by decide : 1 ≤ 16).trans h16)
  have ht := hm.trans (mul (one h₄) (plus h₂ (one hd) (one hf)))
  have hp := hn.trans hf
  have hb := hs.trans hd
  have hc := Nat.pow_le_pow_left ht 2
  rw [← pow_mul] at hc
  apply (x.diagonal 1 1).width_le
  · exact h16.trans (Nat.le_self_pow (by decide) _)
  · exact up h₂ (plus h₂ ht h₁) (by decide)
  · exact up h₂ (plus h₂ (one hb) h₁) (by decide)
  · exact up h₂ (plus h₂ (one (hk.trans hp)) h₁) (by decide)
  · exact up h₂ (plus h₂ (mul (one hp) (one hp)) h₁) (by decide)
  · exact up h₂ (hg.trans hc) (by decide)
  exact up h₂ (hq.trans (Nat.pow_le_pow_left hb 2)) (by decide)


end GI.LogSquared.Wide.Joined
end
