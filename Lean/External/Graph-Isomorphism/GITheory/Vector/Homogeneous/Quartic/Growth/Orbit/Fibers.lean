module

public import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup
public import Mathlib.GroupTheory.Subgroup.Centralizer
public import Mathlib.Algebra.Group.Conj

@[expose] public section

/-!
# Power fibers in a central cyclic subgroup

A common tag and a common power determine a group element up to a
root of unity in the cyclic subgroup. Choose one representative per
occupied tag. This gives an injection even if a tag has no canonical
lift and the map to the tagged elements has a kernel.
-/

namespace GI.Quartic.Growth

open Subgroup

variable {K : Type*} [Group K] [Finite K]

private theorem cyclic_roots (A : Subgroup K) [IsCyclic A] {n : ℕ} (hn : 0 < n) :
    Nat.card {a : A // a ^ n = 1} ≤ n := by
  classical
  let _ := Fintype.ofFinite A
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
  exact IsCyclic.card_pow_eq_one_le hn

theorem tagged_range {X Y : Type*} [Finite Y] (A : Subgroup K) [IsCyclic A]
    (f : X → K) (p : X → Y) {n : ℕ} (hn : 0 < n)
    (agree : ∀ i j, p i = p j → (f i)⁻¹ * f j ∈ A ∧ ((f i)⁻¹ * f j)^n = 1) :
    Nat.card (Set.range f) ≤ Nat.card Y * n := by
  let r (z : Set.range f) : X := z.property.choose
  let tag (z : Set.range f) := Set.rangeFactorization p (r z)
  let base (y : Set.range p) := f y.property.choose
  let delta (z : Set.range f) := (base (tag z))⁻¹ * z.val
  have hd (z : Set.range f) : delta z ∈ A ∧ delta z ^ n = 1 := by
    have h := agree (tag z).property.choose (r z) (tag z).property.choose_spec
    rw [show f (r z) = z.val from z.property.choose_spec] at h
    exact h
  let encode : Set.range f → Y × {a : A // a^n = 1} := fun z =>
    ⟨(tag z).val,⟨⟨delta z,(hd z).1⟩,Subtype.ext (hd z).2⟩⟩
  have hi : Function.Injective encode := by
    intro z y h
    have ht : tag z = tag y := Subtype.ext (congrArg Prod.fst h)
    have he : delta z = delta y :=
      congrArg (fun q : Y × {a : A // a^n = 1} => q.2.val.val) h
    unfold delta at he
    rw [ht] at he
    exact Subtype.ext (mul_left_cancel he)
  apply (Nat.card_le_card_of_injective _ hi).trans
  rw [Nat.card_prod]
  exact Nat.mul_le_mul_left _ (cyclic_roots A hn)

omit [Finite K] in
theorem same_power {A E : Subgroup K} (hc : A ≤ centralizer (E : Set K))
    {x y : K} {n : ℕ} (hx : x ∈ E) (ha : x⁻¹ * y ∈ A) (h : x^n = y^n) :
    (x⁻¹ * y)^n = 1 := by
  have comm : Commute x (x⁻¹ * y) := mem_centralizer_iff.mp (hc ha) _ hx
  have he := comm.mul_pow n
  rw [mul_inv_cancel_left,← h] at he
  exact mul_left_cancel ((he.symm).trans (mul_one _).symm)

end GI.Quartic.Growth
