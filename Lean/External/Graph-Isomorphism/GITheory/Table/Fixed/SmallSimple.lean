module

public import GITheory.Group.Semisimple.Alternatives
public import GITheory.Bound.Cost.Scale

@[expose] public section

/-!
# Numbering projective special linear factors

The field size and the projective dimension together bound the
whole group by P^9. The proved outer order estimate then bounds the
local automorphism image by P^33. The sparse merge consequently needs
no separate order or generator assumption for these factors.
-/

namespace GI.Simple

open scoped MatrixGroups

universe u

variable {T : Type u} [Group T] [Finite T] [Nontrivial T] {d : ℕ}

private theorem projective_size {a q : ℕ} (ha : 1 ≤ a)
    (hq : 2 ≤ q) (h : q ^ a ≤ d) :
    q ^ ((a + 2) * (a + 2)) ≤ (Scales.mk d).P ^ 9 := by
  let r := (Scales.mk d).r
  have hd : d ≤ 2 ^ r := le_trans (Nat.le_add_right _ 2) (Nat.le_pow_clog (by decide) _)
  have hr : a ≤ r := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    ((Nat.pow_le_pow_left hq a).trans (h.trans hd))
  have he : (a + 2) * (a + 2) ≤ a * (r * 9) := by
    apply le_trans (Nat.mul_le_mul (show a + 2 ≤ a * 3 by omega)
      (show a + 2 ≤ r * 3 by omega))
    rw [show 9 = 3 * 3 from rfl]
    exact le_of_eq (by ac_rfl)
  apply le_trans (Nat.pow_le_pow_right (by omega) he)
  rw [Nat.pow_mul]
  apply le_trans (Nat.pow_le_pow_left (h.trans hd) _)
  change (2 ^ r) ^ (r * 9) ≤ (2 ^ (r ^ 2)) ^ 9
  rw [← Nat.pow_mul,← Nat.pow_mul,pow_two,Nat.mul_assoc]

omit [Finite T] [Nontrivial T] in
theorem ProjectiveLinear.small (h : ProjectiveLinear.{_,0} T) (hd : EmbedsSym d T) :
    Nat.card T ≤ (Scales.mk d).P ^ 9 := by
  obtain ⟨n,F,_,_,⟨w⟩⟩ := h
  let p := w.toMonoidHom.comp (QuotientGroup.mk' (Subgroup.center SL(n+2,F)))
  have hp : Function.Surjective p := w.surjective.comp (QuotientGroup.mk'_surjective _)
  have ht := LinearRoot.order_upper p hp
  rw [Nat.card_fin] at ht
  apply le_trans ht
  by_cases hn : n = 0
  · subst n
    have hq := hd.field_size
      ((PowerScalars.projective (Fin 2) F).map w.toMonoidHom w.injective) (by decide)
    have he : Nat.card F ≤ (Scales.mk d).P ^ 2 := by
      rw [pow_two]
      exact hq.trans (Nat.mul_le_mul (Scales.mk d).two_le_P
        ((Nat.le_add_right d 2).trans (Scales.mk d).degree_le_P))
    apply le_trans (Nat.pow_le_pow_left he _)
    rw [← Nat.pow_mul]
    exact Nat.pow_le_pow_right (Scales.mk d).P_pos (by decide)
  · have he : EmbedsSym d PSL(n+2,F) := by
      obtain ⟨f,hf⟩ := hd
      exact ⟨f.comp w.toMonoidHom,hf.comp w.injective⟩
    exact projective_size (by omega) Finite.one_lt_card (LinearRoot.degree he)

theorem ProjectiveLinear.small_aut (h : ProjectiveLinear.{_,0} T) (hd : EmbedsSym d T) :
    Nat.card (MulAut T) ≤ (Scales.mk d).P ^ 33 := by
  have hi : Nat.card (inner T) ≤ Nat.card T :=
    Nat.card_le_card_of_surjective _ MulAut.conj.rangeRestrict_surjective
  have hp := (Nat.le_add_right d 2).trans (Scales.mk d).degree_le_P
  rw [Subgroup.card_eq_card_quotient_mul_card_subgroup (inner T),
    show 33 = 24 + 9 from rfl,pow_add]
  exact Nat.mul_le_mul ((h.outer hd).trans (Nat.pow_le_pow_left hp _)) (hi.trans (h.small hd))

variable {a b : ℕ}

def sparseExponent (a b : ℕ) := 33 + a + a * b

omit [Nontrivial T] in
theorem SmallPresentations.sparse [IsSimpleGroup T] [Group.IsPerfect T]
    (h : SmallPresentations.{u} d (Scales.mk d).P a b) (hd : EmbedsSym d T)
    (ha : ¬ NaturalAlternating T) :
    Nat.card T ≤ (Scales.mk d).P ^ sparseExponent a b ∧
      Nat.card (MulAut T) ≤ (Scales.mk d).P ^ sparseExponent a b := by
  have hp := (Scales.mk d).P_pos
  unfold sparseExponent
  by_cases he : ProjectiveLinear.{_,0} T
  · exact ⟨(he.small hd).trans (Nat.pow_le_pow_right hp (by omega)),
      (he.small_aut hd).trans (Nat.pow_le_pow_right hp (by omega))⟩
  obtain ⟨ht,l,hl,hb⟩ := h T hd ha he
  have hu := (aut_generators l hl hb).trans (Nat.pow_le_pow_left ht b)
  rw [← pow_mul] at hu
  exact ⟨ht.trans (Nat.pow_le_pow_right hp (by omega)),hu.trans (Nat.pow_le_pow_right hp (by omega))⟩

end GI.Simple
