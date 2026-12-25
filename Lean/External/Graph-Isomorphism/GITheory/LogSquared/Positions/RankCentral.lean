module

public import GITheory.LogSquared.Positions.RankDelete

@[expose] public section

/-!
# Both profile inequalities when the joint kernel is central
-/

noncomputable section
namespace GI.LogSquared.Positions
open GI.Vector.Source Function Subgroup

namespace RankDelete
open Module
open scoped GI.Linear
variable {E V : Type} [Field E] [AddCommGroup V] [Module E V]
    {J : Subgroup (V ≃ₗ[E] V)} {c w : ℕ}
variable {I : Type} [Fintype I] {T : I → Type} [∀ i, Group (T i)]
    [∀ i, Finite (T i)] [∀ i, IsSimpleGroup (T i)] [∀ i, Group.IsPerfect (T i)]

variable [Finite V] (hi : Linear.Primitive J) (ih : NormalProfiles J c w)
    (p : J →* ∀ i, T i) (hp : Surjective p) (hk : p.ker ≤ center J)

omit [∀ i, Finite (T i)] [∀ i, IsSimpleGroup (T i)] [∀ i, Group.IsPerfect (T i)] in
theorem remove_card (j : I) [Fintype {i // i ≠ j}] :
    2 ^ Fintype.card I = (2:ℕ) * 2 ^ Fintype.card {i // i ≠ j} := by
  classical
  rw [RankThrough.partition (fun i => i = j),Fintype.card_subtype_eq,pow_one]

include hi ih hp hk

theorem remove (j : I) [Fintype {i // i ≠ j}] :
    ∃ s, 2*s ≤ finrank E V ∧ Profile (fun i : {i // i ≠ j} => T i.val) s c w := by
  obtain ⟨s,hs,h⟩ := NormalProfiles.half ih hi _ (noncommuting p hp hk j)
  exact ⟨s,hs,h _ (others p hp j)⟩

theorem central [Finite E] (hc : 0 < c) (hw : 2 * Nat.clog 2 (Nat.card E) ≤ w) :
    Profile T (finrank E V) c w := by
  classical
  have := hi.1.nontrivial
  let _ : FiniteDimensional E V := Module.Finite.of_finite
  constructor
  · rcases isEmpty_or_nonempty I with he | hI
    · rw [Fintype.card_eq_zero_iff.mpr he,pow_zero]
      exact Nat.one_le_pow _ _ finrank_pos
    let j := Classical.choice hI
    obtain ⟨s,hs,h⟩ := remove hi ih p hp hk j
    rw [remove_card j]
    apply le_trans _ (Nat.pow_le_pow_left hs c)
    rw [mul_pow]
    exact Nat.mul_le_mul (Nat.le_self_pow hc.ne' _) h.count
  intro i
  rcases subsingleton_or_nontrivial I with hI|hI
  · have : Nonempty I := ⟨i⟩
    have hμ := RankThrough.degree (Test.natural J).toPerm (coord p i)
      (coord_surjective hp i) (Test.natural_faithful.le.trans bot_le)
    have hl : Nat.clog 2 (Simple.minIndex (T i)) ≤
        finrank E V * Nat.clog 2 (Nat.card E) := by
      apply Nat.clog_le_of_le_pow
      rw [mul_comm,pow_mul]
      rw [Module.natCard_eq_pow_finrank (K := E)] at hμ
      exact hμ.trans (Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) _) _)
    rw [Fintype.card_eq_one_iff.mpr ⟨i,fun j => Subsingleton.elim _ _⟩,pow_one]
    apply (Nat.mul_le_mul (Nat.le_self_pow (show 2*c ≠ 0 by omega) 2)
      (Nat.pow_le_pow_left hl (2*c))).trans
    rw [← mul_pow,mul_left_comm]
    exact Nat.pow_le_pow_left (Nat.mul_le_mul_left _ hw) _
  obtain ⟨j,hj⟩ := exists_ne i
  obtain ⟨s,hs,h⟩ := remove hi ih p hp hk j
  rw [remove_card j,mul_assoc]
  apply le_trans _ (Nat.pow_le_pow_left (Nat.mul_le_mul_right w hs) (2*c))
  rw [mul_assoc 2 s w,mul_pow]
  exact Nat.mul_le_mul (Nat.le_self_pow (by omega) _) (h.degree ⟨i,Ne.symm hj⟩)

end RankDelete

end GI.LogSquared.Positions
end

