module

public import GITheory.Group.Symplectic.Order
public import GITheory.Group.Symplectic.Matrix

@[expose] public section

/-!
# The projective symplectic family

All positive ranks and finite fields are allowed. Simplicity of the
target is used for generation. The order estimate itself applies to
any nontrivial central quotient.
-/

namespace GI

open Matrix
universe u v

variable {T : Type*} [Group T] {d : ℕ}

namespace Symplectic

theorem plane (F : Type v) [Field F] [Finite F] (n : ℕ) [NeZero n] :
    ∃ (E : Type) (_ : Field E) (_ : Finite E) (_ : Algebra F E)
      (ℓ : E →ₗ[F] F), ℓ 1 = 1 ∧ Nonempty (Sp ℓ ≃* symplecticGroup (Fin n) F) := by
  let p := ringChar F
  let : CharP F p := ringChar.charP _
  let : NeZero p := ⟨CharP.char_ne_zero_of_finite F _⟩
  let : Fact p.Prime := CharP.char_is_prime_of_pos F p
  let E := FiniteField.Extension F p n
  let b := Module.finBasisOfFinrankEq F E (FiniteField.finrank_extension F p n)
  obtain ⟨ℓ,hl⟩ := Module.Projective.exists_dual_eq_one F (one_ne_zero (α := E))
  exact ⟨E,inferInstance,inferInstance,inferInstance,ℓ,hl,⟨matrixEquiv b hl⟩⟩

end Symplectic

namespace Simple

/-- Positive-rank standard symplectic matrices modulo the center. -/
def ProjectiveSymplectic (T : Type u) [Group T] : Prop :=
  ∃ (n : ℕ) (F : Type v) (_ : Field F) (_ : Finite F),
    Nonempty ((symplecticGroup (Fin (n+1)) F ⧸
      Subgroup.center (symplecticGroup (Fin (n+1)) F)) ≃* T)

theorem ProjectiveSymplectic.cover (h : ProjectiveSymplectic.{_,v} T) :
    ∃ (F : Type v) (E : Type) (_ : Field F) (_ : Field E) (_ : Finite F) (_ : Finite E)
      (_ : Algebra F E) (ℓ : E →ₗ[F] F) (q : Symplectic.Sp ℓ →* T),
      ℓ 1 = 1 ∧ Function.Surjective q ∧ q.ker ≤ Subgroup.center (Symplectic.Sp ℓ) := by
  obtain ⟨n,F,_,_,⟨e⟩⟩ := h
  obtain ⟨E,_,_,_,ℓ,hl,⟨w⟩⟩ := Symplectic.plane F (n+1)
  let p := QuotientGroup.mk' (Subgroup.center (symplecticGroup (Fin (n+1)) F))
  let q := e.toMonoidHom.comp (p.comp w.toMonoidHom)
  refine ⟨F,E,‹Field F›,‹Field E›,‹Finite F›,‹Finite E›,‹Algebra F E›,ℓ,q,hl,
    e.surjective.comp ((QuotientGroup.mk'_surjective _).comp w.surjective),?_⟩
  intro g hg
  have h₁ : p (w g) = 1 := e.injective ((show e (p (w g)) = 1 from hg).trans (map_one e).symm)
  have h₂ := (QuotientGroup.eq_one_iff (w g)).mp h₁
  apply Subgroup.mem_center_iff.mpr
  intro x
  apply w.injective
  rw [map_mul,map_mul]
  exact Subgroup.mem_center_iff.mp h₂ _

theorem ProjectiveSymplectic.small [Finite T] [Nontrivial T]
    (h : ProjectiveSymplectic.{_,v} T) (hd : EmbedsSym d T) :
    Nat.card T ≤ (Scales.mk d).P ^ 16 := by
  obtain ⟨F,E,_,_,_,_,_,ℓ,q,_,hq,hk⟩ := h.cover
  exact Symplectic.small q hq hk hd

theorem ProjectiveSymplectic.four [IsSimpleGroup T] (h : ProjectiveSymplectic.{_,v} T) :
    ∃ s : List T, listGroup s = ⊤ ∧ s.length = 4 := by
  obtain ⟨F,E,_,_,_,_,_,ℓ,q,hl,hq,hk⟩ := h.cover
  exact Symplectic.four q hq hk hl

theorem ProjectiveSymplectic.small_aut [Finite T] [IsSimpleGroup T]
    (h : ProjectiveSymplectic.{_,v} T) (hd : EmbedsSym d T) :
    Nat.card (MulAut T) ≤ (Scales.mk d).P ^ 64 := by
  obtain ⟨F,E,_,_,_,_,_,ℓ,q,hl,hq,hk⟩ := h.cover
  exact Symplectic.small_aut q hq hk hl hd

end Simple
end GI
