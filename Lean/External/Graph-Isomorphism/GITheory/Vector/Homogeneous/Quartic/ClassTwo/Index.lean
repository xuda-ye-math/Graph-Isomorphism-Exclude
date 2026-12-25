module

public import GITheory.Vector.Homogeneous.Quartic.ClassTwo.ActionBound
public import GITheory.Group.Simple.Conjugation

@[expose] public section

/-!
# Conjugation on a normal subgroup with a scalar center

After restricting to the centralizer of the scalar subgroup, every
conjugation on the normal subgroup fixes its center pointwise. Thus
the cost of the scalar action is its actual index, independently of
the scalar subgroup's order.
-/

namespace GI.Quartic

open Subgroup GI.Linear.Aut

variable {K : Type*} [Group K] (A E : Subgroup K)

private theorem center_subgroup
    (hc : A ≤ centralizer (E : Set K)) (hz : E ⊓ centralizer (E : Set K) ≤ A) :
    center E = A.subgroupOf E := by
  ext x
  rw [mem_center_iff, mem_subgroupOf]
  constructor
  · intro hx
    exact hz ⟨x.property, mem_centralizer_iff.mpr
      (fun g hg => congrArg Subtype.val (hx ⟨g,hg⟩))⟩
  · exact fun hx g => Subtype.ext (mem_centralizer_iff.mp (hc hx) _ g.property)

private theorem center_fixed [E.Normal] (hz : E ⊓ centralizer (E : Set K) ≤ A) :
    ((GI.Simple.conjugation (M := E) (MulEquiv.refl E)).comp
      (centralizer (A : Set K)).subtype).range ≤ (restrict E).ker := by
  rintro _ ⟨g,rfl⟩
  apply MonoidHom.mem_ker.mpr
  apply MulEquiv.ext
  intro x
  have hx : x.val.val ∈ A :=
    hz ⟨x.val.property, mem_centralizer_iff.mpr
      (fun y hy => congrArg Subtype.val (mem_center_iff.mp x.property ⟨y,hy⟩))⟩
  apply Subtype.ext
  apply Subtype.ext
  change g.val * x.val.val * g.val⁻¹ = x.val.val
  rw [← mem_centralizer_iff.mp g.property _ hx, mul_inv_cancel_right]

theorem class_two_index [Finite K] [A.Normal] [E.Normal]
    (hl : A ≤ E) (hc : A ≤ centralizer (E : Set K))
    (hz : E ⊓ centralizer (E : Set K) ≤ A)
    {R : Type*} [CommRing R] [IsDomain R]
    (φ : A →* R) (hi : Function.Injective φ) :
    (centralizer (E : Set K)).index ≤
      (centralizer (A : Set K)).index *
        Nat.card (E ⧸ A.subgroupOf E) ^ (Nat.log 2 (Nat.card (E ⧸ A.subgroupOf E)) + 1) := by
  have hcenter := center_subgroup A E hc hz
  let e := (MulEquiv.subgroupCongr hcenter).trans (subgroupOfEquivOfLe hl)
  let C := centralizer (A : Set K)
  let ρ := (GI.Simple.conjugation (M := E) (MulEquiv.refl E)).comp C.subtype
  have hker : ρ.ker = (centralizer (E : Set K)).subgroupOf C := by
    rw [← GI.Simple.conjugation_kernel (M := E) (MulEquiv.refl E)]
    rfl
  have h : (centralizer (E : Set K)).relIndex C = Nat.card ρ.range := by
    rw [relIndex, ← hker, index_ker]
  have he := central_action_bound ρ.range (center_fixed A E hz)
    (φ.comp e.toMonoidHom) (hi.comp e.injective)
  rw [Nat.card_congr (QuotientGroup.quotientMulEquivOfEq hcenter).toEquiv] at he
  rw [← relIndex_mul_index (show centralizer (E : Set K) ≤ C from centralizer_le hl),
    h, Nat.mul_comm]
  exact Nat.mul_le_mul_left _ he

end GI.Quartic
