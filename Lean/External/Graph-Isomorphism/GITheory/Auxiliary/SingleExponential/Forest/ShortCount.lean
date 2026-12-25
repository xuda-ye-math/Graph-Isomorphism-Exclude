module

public import GITheory.Auxiliary.SingleExponential.Forest.Arithmetic
public import Mathlib.Data.Finite.Perm
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.GroupTheory.Perm.Support

@[expose] public section

/-!
# Permutations with small support

List a support mask, then a permutation of that mask. The factorial
estimate makes this a single exponential family, independently of the
order of the acting group.
-/

namespace GI.Auxiliary.SingleExponential.Forest

open Equiv

variable {G X : Type*} [Group G] [Fintype X] [DecidableEq X] (π : G →* Perm X)

def Short (g : G) := (π g).support.card ^ 2 ≤ 9 * Fintype.card X

def shortGroup := Subgroup.closure {g | Short π g}

theorem Short.conj {π : G →* Perm X} {g : G} (h : Short π g) (k : G) : Short π (k*g*k⁻¹) := by
  rw [Short,map_mul,map_mul,map_inv,Perm.card_support_conj]
  exact h

instance : (shortGroup π).Normal := by
  rw [← Subgroup.normalizer_eq_top_iff,← top_le_iff,shortGroup,Subgroup.le_normalizer_closure_iff]
  exact fun k _ g hg => Subgroup.subset_closure (Short.conj hg k)

theorem short_count (hinj : Function.Injective π) :
    Nat.card {g : G // Short π g} ≤ 2 ^ (10 * Fintype.card X) := by
  let S := {s : Finset X // s.card ^ 2 ≤ 9 * Fintype.card X}
  let code := fun g : {g : G // Short π g} =>
    (⟨⟨(π g.val).support,g.property⟩,(π g.val).subtypePerm (fun _ => Perm.apply_mem_support)⟩ :
      Σ s : S, Perm s.val)
  have inj : Function.Injective code := by
    intro a b h
    apply Subtype.ext
    apply hinj
    have inv (g : {g : G // Short π g}) : Perm.ofSubtype (code g).2 = π g.val :=
      (Perm.ofSubtype_eq_iff (s := (π g.val).support) (fun _ => Perm.apply_mem_support)).mpr ⟨le_rfl,fun _ => rfl⟩
    rw [← inv a,← inv b,h]
  refine (Nat.card_le_card_of_injective _ inj).trans ?_
  rw [Nat.card_sigma]
  have hs (s : S) : Nat.card (Perm s.val) ≤ 2 ^ (9 * Fintype.card X) := by
    rw [Nat.card_perm,Nat.card_eq_fintype_card,Fintype.card_coe]
    exact narrow_factorial _ _ s.property
  refine (Finset.sum_le_sum (fun s _ => hs s)).trans ?_
  rw [Finset.sum_const,Finset.card_univ,smul_eq_mul]
  have hc : Fintype.card S ≤ Fintype.card (Finset X) := Fintype.card_subtype_le _
  refine (Nat.mul_le_mul_right _ hc).trans ?_
  rw [Fintype.card_finset,← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

end GI.Auxiliary.SingleExponential.Forest
