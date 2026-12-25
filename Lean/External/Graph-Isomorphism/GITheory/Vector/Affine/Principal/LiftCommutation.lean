module

public import GITheory.Vector.Affine.Principal.DefectBound

@[expose] public section

/-!
# Lifting centralizers of perfect subgroups

If the denominator acts centrally, a projective centralizer acts on a
lift by central discrepancies. Commutators annihilate the discrepancies,
so a perfect image is centralized already before taking the quotient.
-/

namespace GI.Vector.Affine.Slots

open Subgroup
open scoped commutatorElement

variable {G H L : Type*} [Group G] [Group H] [Group L]
    (f : G →* H) (q : G →* L) (J : Subgroup G) (g : G)
    (hs : ∀ a ∈ q.ker, ∀ x, f a * f x = f x * f a)
    (hc : ∀ a ∈ J, q g * q a = q a * q g)

include hs hc

theorem defect_commutes (u : J) (x : G) : f ⁅g,u.val⁆ * f x = f x * f ⁅g,u.val⁆ :=
  hs _ (by
    rw [MonoidHom.mem_ker,map_commutatorElement,commutatorElement_eq_one_iff_mul_comm]
    exact hc _ u.property) _

def scalarCommutator (hs : ∀ a ∈ q.ker, ∀ x, f a * f x = f x * f a)
    (hc : ∀ a ∈ J, q g * q a = q a * q g) : J →* H where
  toFun u := f ⁅g,u.val⁆
  map_one' := by simp
  map_mul' u v := by
    have h : ⁅g,u.val*v.val⁆ =
        ⁅g,u.val⁆ * (u.val * ⁅g,v.val⁆ * u.val⁻¹) := by
      simp only [commutatorElement_def]
      group
    change f ⁅g,u.val*v.val⁆ = _
    rw [h,map_mul,map_mul,map_mul,map_inv,← defect_commutes f q J g hs hc v,
      mul_inv_cancel_right]

theorem perfect_commutes [Group.IsPerfect (J.map q)] :
    ∀ u ∈ J, f g * f u = f u * f g := by
  let K := (centralizer {f g}).comap f
  have hd : ⁅J,J⁆ ≤ K := by
    apply Subgroup.commutator_le.mpr
    intro a ha b hb
    let a' : J := ⟨a,ha⟩
    let b' : J := ⟨b,hb⟩
    let χ := scalarCommutator f q J g hs hc
    have he : χ ⁅a',b'⁆ = 1 := by
      rw [map_commutatorElement,commutatorElement_eq_one_iff_mul_comm]
      exact defect_commutes f q J g hs hc a' _
    apply mem_centralizer_singleton_iff.mpr
    symm
    rw [commute_iff_eq,← commutatorElement_eq_one_iff_mul_comm,← map_commutatorElement]
    exact he
  have hk : q.ker ≤ K := fun a ha => mem_centralizer_singleton_iff.mpr (hs a ha g)
  have hj : J ≤ ⁅J,J⁆ ⊔ q.ker := by
    rw [← comap_map_eq,← map_le_iff_le_comap,map_commutator,Subgroup.isPerfect_iff.mp
      (inferInstance : Group.IsPerfect (J.map q))]
  exact fun u hu => (mem_centralizer_singleton_iff.mp ((sup_le hd hk) (hj hu))).symm

end GI.Vector.Affine.Slots
