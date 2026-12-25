module

public import GITheory.Group.Unitary.Degree

@[expose] public section

/-!
# The projective special unitary family

The bound uses Mathlib's matrices with conjugate transpose. Both
small dimensions and characteristic two are included. The involution
is required to be nonidentity to distinguish orthogonal matrices.
-/

namespace GI

open Matrix
universe u v

variable {F : Type v} [Field F] [StarRing F] [Finite F]
  {I : Type*} [Fintype I] [DecidableEq I]
  {T : Type u} [Group T] [Finite T] {d : ℕ}

namespace Hermitian

omit [Finite F] [Finite T] in
theorem two_le [Nontrivial T] (p : specialUnitaryGroup I F →* T)
    (hp : Function.Surjective p) : 2 ≤ Nat.card I := by
  by_contra! h
  let _ : Subsingleton I := Finite.card_le_one_iff_subsingleton.mp (by omega)
  obtain ⟨t,ht⟩ := exists_ne (1 : T)
  obtain ⟨g,rfl⟩ := hp t
  have he : g = 1 := by
    apply Subtype.ext
    ext i j
    rw [Subsingleton.elim j i]
    have hdet := (mem_specialUnitaryGroup_iff.mp g.property).2
    rw [det_eq_elem_of_subsingleton _ i] at hdet
    exact hdet.trans (Matrix.one_apply_eq i).symm
  exact ht (he ▸ map_one p)

theorem alternative [Nontrivial T] {z : F} (hz : star z ≠ z)
    (p : specialUnitaryGroup I F →* T) (hp : Function.Surjective p)
    (hk : p.ker ≤ Subgroup.center (specialUnitaryGroup I F)) (hd : EmbedsSym d T) :
    Nat.card T ≤ d ^ 128 ∨ Simple.PairedLinear.{u,v} T 4 := by
  by_cases h : 4 ≤ Nat.card I
  · exact large hz h p hp hk hd
  have hf := degree hz (two_le p hp) p hk hd
  have hh := (Nat.card_le_card_of_surjective _ hp).trans
    (Nat.card_le_card_of_injective (fun g : specialUnitaryGroup I F => g.val)
      Subtype.val_injective)
  rw [Matrix.card_matrix] at hh
  have hm : Nat.card I * Nat.card I ≤ 9 := Nat.mul_le_mul (by omega : Nat.card I ≤ 3) (by omega : Nat.card I ≤ 3)
  refine Or.inl (hh.trans ((Nat.pow_le_pow_left hf _).trans ?_))
  rw [← pow_mul]
  exact Nat.pow_le_pow_right (by have := hd.two_le; omega) (by omega)

end Hermitian

namespace Simple

def ProjectiveUnitary (T : Type u) [Group T] : Prop :=
  ∃ (n : ℕ) (F : Type v) (_ : Field F) (_ : StarRing F) (_ : Finite F),
    (∃ z : F, star z ≠ z) ∧ Nonempty ((specialUnitaryGroup (Fin n) F ⧸
      Subgroup.center (specialUnitaryGroup (Fin n) F)) ≃* T)

theorem ProjectiveUnitary.alternative [Nontrivial T] (h : ProjectiveUnitary.{u,v} T)
    (hd : EmbedsSym d T) : Nat.card T ≤ d ^ 128 ∨ PairedLinear.{u,v} T 4 := by
  obtain ⟨n,F,_,_,_,⟨z,hz⟩,⟨e⟩⟩ := h
  let p := QuotientGroup.mk' (Subgroup.center (specialUnitaryGroup (Fin n) F))
  apply Hermitian.alternative hz (e.toMonoidHom.comp p)
    (e.surjective.comp (QuotientGroup.mk'_surjective _)) _ hd
  intro g hg
  exact (QuotientGroup.eq_one_iff g).mp
    (e.injective ((show e (p g) = 1 from hg).trans (map_one e).symm))

theorem ProjectiveUnitary.small_aut [IsSimpleGroup T] (h : ProjectiveUnitary.{u,v} T)
    (hd : EmbedsSym d T) : Nat.card (MulAut T) ≤ (Scales.mk d).P ^ 17408 := by
  rw [← show ClassicalGroup.exponent 4 = 17408 by decide]
  rcases h.alternative hd with ho|hw
  · have hp : 0 < (Scales.mk d).P := by unfold Scales.P; positivity
    exact (aut_polynomial ho).trans (Nat.pow_le_pow_right hp
      (show 128^2 ≤ ClassicalGroup.exponent 4 by decide))
  exact hw.small_aut hd

end Simple
end GI
