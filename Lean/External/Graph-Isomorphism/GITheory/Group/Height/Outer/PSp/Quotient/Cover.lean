module

public import GITheory.Group.Symplectic.RankOne
public import GITheory.Group.LinearRoot.Outer

@[expose] public section

/-!
# A symplectic cover with a certified rank

Rank one is already in the projective linear family. Higher ranks have
an extension-plane presentation whose extension degree is at least two,
as required for projective geometry.
-/

namespace GI.Simple

open GI.Symplectic

universe v

theorem ProjectiveSymplectic.linear_or_cover {T : Type*} [Group T]
    (h : ProjectiveSymplectic.{_,v} T) :
    ProjectiveLinear.{_,v} T ∨
    ∃ (F : Type v) (E : Type) (_ : Field F) (_ : Field E) (_ : Finite F) (_ : Finite E)
      (_ : Algebra F E) (ℓ : E →ₗ[F] F) (q : Sp ℓ →* T), ℓ 1 = 1 ∧
      Function.Surjective q ∧ q.ker ≤ Subgroup.center (Sp ℓ) ∧ 2 ≤ Module.finrank F E := by
  obtain ⟨n,F,_,_,⟨e⟩⟩ := h
  cases n with
  | zero => exact Or.inl ⟨0,F,inferInstance,inferInstance,⟨(rankOneProjective F).trans e⟩⟩
  | succ n =>
    let p := ringChar F
    let : CharP F p := ringChar.charP _
    let : NeZero p := ⟨CharP.char_ne_zero_of_finite F _⟩
    let : Fact p.Prime := CharP.char_is_prime_of_pos F p
    let E := FiniteField.Extension F p (n+2)
    have hr : Module.finrank F E = n+2 := FiniteField.finrank_extension F p (n+2)
    let b := Module.finBasisOfFinrankEq F E hr
    obtain ⟨ℓ,hl⟩ := Module.Projective.exists_dual_eq_one F (one_ne_zero (α := E))
    let w := matrixEquiv b hl
    let t := (QuotientGroup.congr _ _ w (Subgroup.map_center_eq w)).trans e
    let q := t.toMonoidHom.comp (QuotientGroup.mk' (Subgroup.center (Sp ℓ)))
    refine Or.inr ⟨F,E,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,ℓ,q,hl,
      t.surjective.comp (QuotientGroup.mk'_surjective _),?_,by omega⟩
    intro x hx
    exact (QuotientGroup.eq_one_iff x).mp
      (t.injective ((show t _ = 1 from hx).trans (map_one t).symm))

end GI.Simple
