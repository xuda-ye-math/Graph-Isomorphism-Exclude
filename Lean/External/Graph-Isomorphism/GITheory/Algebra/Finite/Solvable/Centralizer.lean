module

public import GITheory.Algebra.Finite.Solvable.Chief

@[expose] public section

/-!
# Centralizing an additional chief layer

Once both the center and the central quotient of a class-two layer are
fixed, the possible remaining automorphisms inject into the group of
characters of the quotient. The two indices multiply to at most the
fourteenth power of the order of the quotient.
-/

namespace GI.FiniteAlgebra.Solvable

open GI.Linear Subgroup

variable {G : Type*} [Group G] {A N : Subgroup G} [A.Normal] [N.Normal]
  (ha : A ≤ N) (hz : center N = A.subgroupOf N)

include hz in
theorem image_in_kernel (D : Subgroup G) (hd : D ≤ centralizer (A : Set G))
    (hk : D ≤ sectionKernel A N) : D.map MulAut.conjNormal ≤ (Aut.pair N).ker := by
  rintro _ ⟨g,hg,rfl⟩
  apply MonoidHom.mem_ker.mpr
  apply Prod.ext
  · change Aut.restrict N (MulAut.conjNormal g) = 1
    apply MulEquiv.ext
    intro x
    have hx : x.val.val ∈ A := hz.le x.property
    apply Subtype.ext
    apply Subtype.ext
    change g * x.val.val * g⁻¹ = x.val.val
    rw [← mem_centralizer_iff.mp (hd hg) _ hx,mul_inv_cancel_right]
  · change Aut.project N (MulAut.conjNormal g) = 1
    apply MulEquiv.ext
    intro x
    refine QuotientGroup.induction_on x fun n => ?_
    apply QuotientGroup.eq_iff_div_mem.mpr
    rw [hz]
    exact sectionKernel_move (hk hg) n.property

variable [Finite G] {R : Type*} [CommRing R] [IsDomain R] (φ : A →* R)
    (hi : Function.Injective φ)

include ha hz hi in
theorem remaining_index (D : Subgroup G) (hd : D ≤ centralizer (A : Set G))
    (hk : D ≤ sectionKernel A N) :
    (centralizer (N : Set G)).relIndex D ≤ A.relIndex N := by
  let e := (MulEquiv.subgroupCongr hz).trans (subgroupOfEquivOfLe ha)
  have hh := Aut.ker_card N (φ.comp e.toMonoidHom) (hi.comp e.injective)
  rw [Nat.card_congr (QuotientGroup.quotientMulEquivOfEq hz).toEquiv] at hh
  have he : (MulAut.conjNormal (H := N)).ker = centralizer (N : Set G) :=
    Simple.conjugation_kernel (MulEquiv.refl N)
  rw [← he,relIndex_ker]
  exact (Subgroup.card_le_of_le (image_in_kernel hz D hd hk)).trans hh

variable [Group.IsSolvable G]

include hz hi in
theorem grow_index (h : ChiefStep A N) {E : Subgroup G} (hae : A ≤ E) :
    (centralizer ((E ⊔ N : Subgroup G) : Set G)).index ≤
      (centralizer (E : Set G)).index * (A.relIndex N)^14 := by
  let C := centralizer (E : Set G)
  let D := C ⊓ sectionKernel A N
  let K := centralizer (N : Set G)
  have h₁ : D.index ≤ C.index * (A.relIndex N)^13 :=
    index_inf_le.trans (Nat.mul_le_mul_left _ (sectionKernel_index h))
  have h₂ : (K ⊓ D).relIndex D ≤ A.relIndex N := by
    rw [inf_relIndex_right]
    exact remaining_index h.strict.le hz φ hi D
      (inf_le_left.trans (centralizer_le hae)) inf_le_right
  have h₃ : K ⊓ D ≤ centralizer ((E ⊔ N : Subgroup G) : Set G) :=
    le_centralizer_iff.mpr (sup_le
      (le_centralizer_iff.mp (inf_le_right.trans inf_le_left : K ⊓ D ≤ C))
      (le_centralizer_iff.mp (inf_le_left : K ⊓ D ≤ K)))
  apply (index_antitone h₃).trans
  rw [← relIndex_mul_index (inf_le_right : K ⊓ D ≤ D)]
  apply (Nat.mul_le_mul h₂ h₁).trans
  rw [pow_succ _ 13, mul_comm (A.relIndex N), mul_assoc]

end GI.FiniteAlgebra.Solvable
