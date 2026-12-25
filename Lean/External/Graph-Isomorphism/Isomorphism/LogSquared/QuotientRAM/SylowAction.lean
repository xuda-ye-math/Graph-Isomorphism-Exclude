module

public import Mathlib.GroupTheory.Sylow
public import Mathlib.GroupTheory.Subgroup.Centralizer

@[expose] public section

/-! # Keeping the conjugation action while normalizing a Sylow subgroup -/

namespace GI.LogSquared.QuotientChief

open scoped Pointwise
open Subgroup

variable {A Q : Type} [Group A] [Finite A] [Group Q] [IsMulCommutative Q]
    {p : ℕ} [Fact p.Prime]

/-- The image of any Sylow subgroup is the entire primary quotient.
An inner adjustment makes the given automorphism stabilize this subgroup
without changing its values modulo the kernel of `q`. -/
theorem sylow_action (q : A →* Q) (onto : Function.Surjective q) (primary : IsPGroup p Q)
    (u : MulAut A) (P : Sylow p A) :
    (P : Subgroup A).map q = ⊤ ∧
      ∃ a : A, (∀ x : A, x ∈ P ↔ u (a⁻¹ * x * a) ∈ P) ∧
        ∀ x : A, q (u (a⁻¹ * x * a)) = q (u x) := by
  constructor
  · rw [← Sylow.coe_mapSurjective onto]
    exact top_unique (IsPGroup.le_sylow_of_normal (primary.to_subgroup _) _)
  obtain ⟨a,ha⟩ := MulAction.exists_smul_eq A P (u⁻¹ • P)
  have fixed : (u * MulAut.conj a) • P = P := by
    rw [mul_smul,← Sylow.smul_def,ha,smul_inv_smul]
  rw [Sylow.ext_iff,Sylow.pointwise_smul_def,Subgroup.pointwise_smul_def] at fixed
  change (P : Subgroup A).map (u * MulAut.conj a).toMonoidHom = P at fixed
  refine ⟨a⁻¹,?_,?_⟩
  · intro x
    rw [inv_inv]
    have h := (Subgroup.mem_map_iff_mem (K := (P : Subgroup A))
      (f := (u * MulAut.conj a).toMonoidHom) (x := x) (u * MulAut.conj a).injective)
    rw [fixed] at h
    exact h.symm
  · intro x
    simp only [map_mul,map_inv,inv_inv]
    rw [(isMulCommutative_iff.mp (inferInstance : IsMulCommutative Q)) _ (q (u x)),
      mul_assoc,mul_inv_cancel,mul_one]

theorem sylow_lift (q : A →* Q) (onto : Function.Surjective q) (primary : IsPGroup p Q)
    (u : MulAut A) :
    ∃ P : Sylow p A, (P : Subgroup A).map q = ⊤ ∧
      ∃ a : A, (∀ x : A, x ∈ P ↔ u (a⁻¹ * x * a) ∈ P) ∧
        ∀ x : A, q (u (a⁻¹ * x * a)) = q (u x) :=
  ⟨Sylow.nonempty.some,sylow_action q onto primary u _⟩

end GI.LogSquared.QuotientChief
