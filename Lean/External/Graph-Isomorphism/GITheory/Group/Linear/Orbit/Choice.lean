module

public import GITheory.Group.Linear.Orbit.Primitive
public import GITheory.Group.Semisimple.PrimitiveChoice

@[expose] public section

/-!
# An orbit certificate for the linear dichotomy

Either the abelian composition factors have small product, or one
of the orbit decompositions gives small local images simultaneously
at every index.
-/

namespace GI.Linear

universe u

variable {K : Type} {V : Type u} [Field K] [Finite K] [AddCommGroup V] [Module K V]
    [Finite V] {H : Subgroup (V ≃ₗ[K] V)} {d M c : ℕ}

namespace Blocks

variable {t : ℕ} (B : Blocks H t)

omit [Finite K] [Finite V] in
theorem gamma (hg : GammaHat d H) (i : Fin t) : GammaHat d (B.restrict i).range :=
  GammaHat.of_surjective _ (B.restrict i).rangeRestrict_surjective (hg.subgroup _)

def Small (R : ℕ) : Prop :=
  ∀ i, Nat.card (B.restrict i).range ≤ Nat.card (B.space i) * R

theorem choice (hi : Irreducible H.subtype) (ht : 1 ≤ t)
    (bound : Simple.ComponentBound.{u} d M c) (hg : GammaHat d H)
    (hp : ∀ i, Primitive (B.restrict i).range) :
    4 * abelianOrder H ≤ Nat.card V^(13 + 3*c) ∨ B.Small (M^c) := by
  by_cases h : ∀ i, 4 * abelianOrder (B.restrict i).range ≤ Nat.card (B.space i)^(13 + 3*c)
  · exact Or.inl (B.product_nonempty le_rfl ht h)
  push Not at h
  obtain ⟨i,ha⟩ := h
  have hs := ((hp i).choice bound (B.gamma hg i)).resolve_left ha.not_ge
  right
  intro j
  rw [B.card_eq hi j i]
  exact (B.local_le hi j i).trans hs

end Blocks

theorem OrbitBlocks.choice (A : ∀ x : {x : V // x ≠ 0}, OrbitBlocks H x.val)
    (hi : Irreducible H.subtype) (bound : Simple.ComponentBound.{u} d M c) (hg : GammaHat d H) :
    4 * abelianOrder H ≤ Nat.card V^(13 + 3*c) ∨ ∃ x, (A x).B.Small (M^c) := by
  obtain ⟨x,hx⟩ := OrbitBlocks.exists_primitive A hi
  have ht : 1 ≤ (A x).t := Nat.succ_le_of_lt (Fin.pos (A x).index)
  exact ((A x).B.choice hi ht bound hg hx).imp_right (fun h => ⟨x,h⟩)

end GI.Linear
