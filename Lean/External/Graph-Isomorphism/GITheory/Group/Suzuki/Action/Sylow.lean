module

public import GITheory.Group.Suzuki.Action.Cells
public import Mathlib.GroupTheory.Nilpotent

@[expose] public section

/-!
# Translations are a Sylow 2-subgroup

The twisting law forces the torus to have no nonidentity elements
of 2-power order. Thus the translation subgroup is self-normalizing
inside any Sylow 2-subgroup containing it.
-/

namespace GI.Suzuki

open Subgroup
variable {F : Type*} [Field F] {π : F ≃+* F} (hπ : ∀ x, π (π x) = x^2)

include hπ in
theorem pow_two_pow_eq_one (x : F) (n : ℕ) (he : x ^ (2^n) = 1) : x = 1 := by
  induction n with
  | zero => simpa using he
  | succ n ih =>
    rw [pow_succ,pow_mul,← hπ] at he
    apply ih
    apply π.injective
    apply π.injective
    rwa [map_one,map_one]

include hπ in
theorem diagonal_pgroup {P : Subgroup (group π)} (hp : IsPGroup 2 P)
    {c : Fˣ} (hc : diagonal π c ∈ P) : c = 1 := by
  obtain ⟨n,hn⟩ := hp ⟨diagonal π c,hc⟩
  have he : (diagonalHom π) (c ^ (2^n)) = (diagonalHom π) 1 := by
    rw [map_pow,map_one]
    exact congrArg Subtype.val hn
  have hu := diagonal_injective π he
  apply Units.ext
  apply pow_two_pow_eq_one hπ c.val n
  simpa using congrArg Units.val hu

theorem U_sylow [Finite F] : ∃ P : Sylow 2 (group π), P.toSubgroup = U hπ := by
  obtain ⟨P,hP⟩ := (U_isPGroup hπ).exists_le_sylow
  let _ : Group.IsNilpotent P.toSubgroup := P.isPGroup.isNilpotent
  refine ⟨P,le_antisymm (subgroupOf_eq_top.mp ?_) hP⟩
  apply normalizerCondition_iff_only_full_group_self_normalizing.mp
    Group.normalizerCondition_of_isNilpotent
  refine le_antisymm ?_ Subgroup.le_normalizer
  rw [← subgroupOf_normalizer_eq hP,normalizer_U]
  rintro ⟨g,hg⟩ (h : g ∈ B hπ)
  change g ∈ U hπ
  obtain ⟨a,b,c,rfl⟩ := h
  have hc := mul_mem (inv_mem (hP (shift_mem_U hπ a b))) hg
  rw [inv_mul_cancel_left] at hc
  rw [diagonal_pgroup hπ P.isPGroup hc,diagonal_one,mul_one]
  exact shift_mem_U hπ _ _

end GI.Suzuki
