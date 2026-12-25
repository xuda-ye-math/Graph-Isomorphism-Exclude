module

public import GITheory.Abelian.Heavy.Normalizer.Blocks

@[expose] public section

/-!
# Uniform bounds for irreducible linear groups

Write w for any integer with at most 2^w vectors. The outer order
exponent c gives the abelian composition product exponent 17+2c.
The simultaneous outer mass bound costs an additional 272+2c.
-/

namespace GI.Abelian.Heavy.Normalizer

open GI.Height GI.Linear Subgroup
open scoped GI.Linear

variable {F V : Type} [Field F] [Finite F] [AddCommGroup V] [Module F V] [Finite V]
    {H : Subgroup (V ≃ₗ[F] V)} {c w : ℕ}

theorem abelian_order (bound : Simple.OuterOrder.{0} c) (hi : Irreducible H.subtype) :
    abelianOrder H ≤ Nat.card V ^ (17+2*c) := by
  apply (Nat.le_mul_of_pos_left _ (by decide : 0 < 4)).trans
  refine irreducible_product (le_refl 4) ?_ V H hi
  intro W _ _ _ J hp
  obtain ⟨A,E,_,_,_,h⟩ := Core.exists_for J
  let C := centralizer (E : Set J)
  let Z := A.subgroupOf C
  let p := QuotientGroup.mk' Z
  have hz : p.ker ≤ center C := by
    rw [QuotientGroup.ker_mk']
    intro a ha
    exact mem_center_iff.mpr fun x => Subtype.ext (mem_centralizer_iff.mp x.property _ (h.le ha)).symm
  have hu := h.radicalFree.linear_section bound.degree.sectionBound p
    (QuotientGroup.mk'_surjective Z) hz (J.subtype.comp C.subtype)
    (J.subtype_injective.comp C.subtype_injective)
  rw [show 17+2*c = 13+2*(2+c) by omega,pow_add]
  exact (h.cost_with_factor hp).trans (Nat.mul_le_mul_left _ hu)

theorem log_power {a : ℕ} (hw : a ≤ 2^w) (k : ℕ) :
    Nat.log 2 (a^k) ≤ k*w := by
  apply (Nat.log_mono_right (Nat.pow_le_pow_left hw k)).trans
  rw [← pow_mul,Nat.log_pow (by decide),mul_comm]

theorem outer (bound : Simple.OuterOrder.{0} c) (hi : Irreducible H.subtype)
    (hw : Nat.card V ≤ 2^w) (N : Subgroup H) [N.Normal] :
    mass (H ⧸ envelope N) ≤ (289+4*c)*w := by
  have ha := (Nat.log_mono_right (b := 2) (abelian_order bound hi)).trans
    (log_power hw (17+2*c))
  have hl := log_power hw (16+2*c)
  have ht := (Nat.log_mono_right hw).trans (Nat.log_pow (by decide : 1 < 2) _).le
  apply (irreducible_cost bound hi N).trans
  have he : (289+4*c)*w = (17+2*c)*w + (16+2*c)*w + 256*w := by
    rw [← add_mul,← add_mul,show 17+2*c+(16+2*c)+256 = 289+4*c by omega]
  rw [he]
  exact Nat.add_le_add (Nat.add_le_add ha hl) (Nat.mul_le_mul_left _ ht)

end GI.Abelian.Heavy.Normalizer
