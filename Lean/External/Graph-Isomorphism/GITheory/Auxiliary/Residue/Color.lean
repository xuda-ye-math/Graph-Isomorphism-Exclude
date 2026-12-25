module

public import GITheory.Auxiliary.Residue.Labels
public import GITheory.Algebra.Finite.LinearAction

@[expose] public section

/-!
# Color classes of primitive central idempotents

The span of a subset of labels detects membership by multiplying
by one label. It follows that a linear group action permuting the
labels matches all colors exactly when it transports the spans of
the color classes.
-/

noncomputable section

namespace GI.Auxiliary.Residue

open Module GI.FiniteAlgebra TensorProduct
open scoped Pointwise

variable {F D : Type*} [Field F] [AddCommGroup D] [Module F D]
variable {A : Type*} [Ring A] [Algebra F A]
variable {G : Type*} [Group G]

namespace Color

def space (F : Type*) [Field F] [Algebra F A] (c : Label A → ℕ) (i : ℕ) :=
  Submodule.span F {x : A | ∃ e : Label A, c e = i ∧ x = e.val}

theorem detected (e : Label A) (c : Label A → ℕ) (i : ℕ) :
    e.val ∈ space F c i ↔ c e = i := by
  refine ⟨fun he => ?_,fun h => Submodule.subset_span ⟨e,h,rfl⟩⟩
  by_contra hn
  have h : space F c i ≤ (LinearMap.mulLeft F e.val).ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨l,hl,rfl⟩
    exact label_mul_eq_zero (fun he => hn (he ▸ hl))
  exact e.property.2.2.1 (e.property.1.eq.symm.trans (h he))

variable (ρ : LinearRight F G A)

def Permutes := ∀ (g : G) (e : Label A), IsLabel (ρ.act g e.val)

namespace Permutes

variable {ρ} (h : Permutes ρ)

def move (g : G) (e : Label A) : Label A := ⟨ρ.act g e.val,h g e⟩

theorem back (g : G) (e : Label A) : h.move g (h.move g⁻¹ e) = e :=
  Subtype.ext (ρ.vectors.inv_act e.val g)

variable {r : ℕ} (c d : Label A → ℕ)

theorem criterion (hc : ∀ e, c e < r) (g : G) :
    (∀ i : Fin r, ρ.subspaces.act (space F c i.val) g = space F d i.val) ↔
      ∀ e, c e = d (h.move g e) := by
  constructor
  · intro f e
    let i : Fin r := ⟨c e,hc e⟩
    exact ((detected (F := F) (h.move g e) d i.val).mp
      ((f i).le ⟨_,(detected e c i.val).mpr rfl,rfl⟩)).symm
  · intro f i
    rw [LinearRight.subspaces_act]
    apply le_antisymm
    · rw [Submodule.map_le_iff_le_comap]
      apply Submodule.span_le.mpr
      rintro _ ⟨e,he,rfl⟩
      exact (detected (F := F) (h.move g e) d _).mpr ((f e).symm.trans he)
    · apply Submodule.span_le.mpr
      rintro _ ⟨e,he,rfl⟩
      have eq : c (h.move g⁻¹ e) = i.val := by rw [f,h.back,he]
      exact ⟨_,(detected (h.move g⁻¹ e) c _).mpr eq,ρ.vectors.inv_act _ _⟩

end Permutes
end Color

end GI.Auxiliary.Residue
