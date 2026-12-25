module

public import GITheory.Group.Height.Outer.Orthogonal.Basic
public import GITheory.Group.Height.Outer.Orthogonal.Cover.Transport

@[expose] public section

/-!
# The derived orthogonal group in one hyperbolic chart

The central quotient of the given derived isometry group becomes an
exact central quotient of the group in the chart. The new quadratic
form has nondegenerate polar form whenever the original form does.
-/

namespace GI.Height.OuterBudget.Quad

open GI.Orthogonal

universe v

variable {T : Type*} {F V : Type v} [Field F] [AddCommGroup V] [Module F V] [Group T]

theorem cover_of_plane {Q : QuadraticForm F V} (P : Plane Q)
    (e : (omegaGroup Q ⧸ Subgroup.center _) ≃* T) :
    ∃ q : Omega P.tail →* T, Function.Surjective q ∧ q.ker = Subgroup.center (Omega P.tail) := by
  let a : Omega P.tail ≃* omegaGroup Q :=
    derivedEquiv P.coords (B := form P.tail) (Q := Q) P.value
  let t := (QuotientGroup.congr _ _ a (Subgroup.map_center_eq a)).trans e
  let p := QuotientGroup.mk' (Subgroup.center (Omega P.tail))
  refine ⟨t.toMonoidHom.comp p,t.surjective.comp (QuotientGroup.mk'_surjective _),?_⟩
  ext g
  change t (p g) = 1 ↔ _
  rw [← map_one t,t.injective.eq_iff]
  exact QuotientGroup.eq_one_iff g

theorem cover [Finite F] [Finite V] (Q : QuadraticForm F V) (hQ : Q.radical = ⊥)
    (hn : 3 ≤ Module.finrank F V) (hd : Q.polarBilin.Nondegenerate)
    (e : (omegaGroup Q ⧸ Subgroup.center _) ≃* T) :
    ∃ (Z : Type v) (_ : AddCommGroup Z) (_ : Module F Z) (_ : Finite Z)
      (R : QuadraticForm F Z) (q : Omega R →* T), R.polarBilin.Nondegenerate ∧
        Module.finrank F V = 2 + Module.finrank F Z ∧ Function.Surjective q ∧
        q.ker = Subgroup.center (Omega R) := by
  obtain ⟨P⟩ := plane hQ hn
  obtain ⟨q,hq,hk⟩ := cover_of_plane P e
  exact ⟨P.rest,inferInstance,inferInstance,inferInstance,P.tail,q,
    P.nondegenerate hd,P.dimension,hq,hk⟩

end GI.Height.OuterBudget.Quad
