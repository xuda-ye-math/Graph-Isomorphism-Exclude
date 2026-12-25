module

public import GITheory.Group.Primitive.Order
public import GITheory.Group.Composition
public import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple

@[expose] public section

/-!
# Primitive images with more than d points

A primitive image of a group in the bounded composition-factor class
cannot contain the full alternating group on more than d letters. Order
comparison already rules out the required embedding of that simple group.
The elementary primitive-order bound then applies to this image.
-/

namespace GI.Tables.Image

variable {d n : ℕ} {G : Type} [Group G] (ρ : RightAction G (Fin n))

theorem class_image (h : GammaHat d G) : GammaHat d ρ.toPerm.range :=
  GammaHat.of_surjective _ ρ.toPerm.rangeRestrict_surjective h

theorem excludes_alternating (hd : 5 ≤ d) (hn : d < n) (h : GammaHat d G) :
    ¬ alternatingGroup (Fin n) ≤ ρ.toPerm.range := by
  intro ha
  have hs : IsSimpleGroup (alternatingGroup (Fin n)) :=
    alternatingGroup.isSimpleGroup (by rw [Nat.card_fin]; omega)
  have hn' : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr (by omega)
  have hg := GammaHat.of_injective (Subgroup.inclusion ha)
    (Subgroup.inclusion_injective ha) (class_image ρ h)
  obtain ⟨f, hf⟩ := hg.simple
  have he := Nat.card_le_card_of_injective f hf
  have h₂ := two_mul_nat_card_alternatingGroup (α := Fin n)
  rw [Nat.card_perm, Nat.card_fin] at h₂ he
  have h₃ := Nat.factorial_le hn
  rw [Nat.factorial_succ] at h₃
  have h₄ := Nat.mul_lt_mul_of_pos_right (show 2 < d+1 by omega) (Nat.factorial_pos d)
  omega

theorem large_primitive_order (hd : 5 ≤ d) (hn : d < n) (h : GammaHat d G)
    (hp : ρ.Primitive) : Nat.card ρ.toPerm.range ≤ 2 ^ (97 * n) := by
  simpa only [Nat.card_fin] using ρ.primitive_order hp (excludes_alternating ρ hd hn h)

end GI.Tables.Image
