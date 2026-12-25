module

public import GITheory.Group.Affine.Reduction

@[expose] public section

/-!
# Direct sums permuted by a linear group

A system of imprimitivity consists of nonzero summands with bijective
addition and a compatible permutation of the summands. No transitivity
or local irreducibility is assumed.
-/

namespace GI.Linear

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

structure Blocks (H : Subgroup (V ≃ₗ[K] V)) (t : ℕ) where
  space : Fin t → Submodule K V
  nontrivial : ∀ i, Nontrivial (space i)
  sum : Function.Bijective (fun x : ∀ i, space i => ∑ i, (x i).val)
  perm : H →* Equiv.Perm (Fin t)
  move : ∀ (g : H) i (x : space i), g.val x.val ∈ space (perm g i)

def Primitive (H : Subgroup (V ≃ₗ[K] V)) : Prop :=
  Irreducible H.subtype ∧ ∀ t, 2 ≤ t → IsEmpty (Blocks H t)

namespace Blocks

variable {H : Subgroup (V ≃ₗ[K] V)} {t : ℕ} (B : Blocks H t)

def add : (∀ i, B.space i) →ₗ[K] V where
  toFun x := ∑ i, (x i).val
  map_add' x y := by simp [Finset.sum_add_distrib]
  map_smul' a x := by simp [Finset.smul_sum]

noncomputable def coordinates : V ≃ₗ[K] (∀ i, B.space i) :=
  (LinearEquiv.ofBijective B.add B.sum).symm

noncomputable def project (i : Fin t) : V →ₗ[K] B.space i :=
  (LinearMap.proj i).comp B.coordinates.toLinearMap

theorem coordinates_single (i : Fin t) (x : B.space i) :
    B.coordinates x.val = Pi.single i x := by
  symm
  apply B.coordinates.symm_apply_eq.mp
  change ∑ j, ((Pi.single i x : ∀ a, B.space a) j).val = x.val
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _) (by
    intro j _ hji
    rw [Pi.single_eq_of_ne hji]
    rfl),Pi.single_eq_same]

theorem project_self (i : Fin t) (x : B.space i) : B.project i x.val = x := by
  change B.coordinates x.val i = x
  rw [B.coordinates_single,Pi.single_eq_same]

theorem project_other {i j : Fin t} (hne : i ≠ j) (x : B.space j) :
    B.project i x.val = 0 := by
  change B.coordinates x.val i = 0
  rw [B.coordinates_single,Pi.single_eq_of_ne hne]

theorem card : Nat.card V = ∏ i, Nat.card (B.space i) := by
  rw [← Nat.card_pi]
  exact Nat.card_congr B.coordinates.toEquiv

theorem smaller [Finite V] (ht : 2 ≤ t) (i : Fin t) :
    Nat.card (B.space i) < Nat.card V := by
  have : Nontrivial (Fin t) := Fin.nontrivial_iff_two_le.mpr ht
  obtain ⟨j,hj⟩ := exists_ne i
  have := B.nontrivial j
  obtain ⟨x,hx⟩ := exists_ne (0 : B.space j)
  have hx' : x.val ∉ B.space i := by
    intro hm
    exact hx ((B.project_self j x).symm.trans (B.project_other hj ⟨x.val,hm⟩))
  let _ := Fintype.ofFinite V
  let _ := Fintype.ofFinite (B.space i)
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]
  exact Fintype.card_subtype_lt hx'

end Blocks
end GI.Linear
