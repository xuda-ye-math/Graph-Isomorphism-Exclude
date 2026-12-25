module

public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.LinearAlgebra.Basis.Fin

@[expose] public section

/-!
# Coordinate charts for maps preserving hyperplanes

Only the forward transport of zero sets of linear forms is required.
Normalizing the image basis by the vector with every coordinate equal
to one removes the ambiguity in the scales of the coordinate axes.
-/

namespace GI.Height.OuterBudget.Symp

variable {F V ι : Type*} [Field F] [AddCommGroup V] [Module F V]

def Planes (F : Type*) {V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (f : V → V) : Prop :=
  ∀ φ : V →ₗ[F] F, ∃ ψ : V →ₗ[F] F, ∀ x, ψ (f x) = 0 ↔ φ x = 0

structure Chart (f : (ι → F) → (ι → F)) : Prop where
  planes : Planes F f
  zero : ∀ x i, f x i = 0 ↔ x i = 0
  ones : f 1 = 1

namespace Chart

variable {f : (ι → F) → (ι → F)} (h : Chart f)

include h

theorem nonzero (x : ι → F) (i : ι) : f x i ≠ 0 ↔ x i ≠ 0 :=
  not_congr (h.zero x i)

theorem line_at [DecidableEq ι] (i : ι) :
    ∃ a : F, a ≠ 0 ∧ f (Pi.single i 1) = a • Pi.single i 1 := by
  refine ⟨_,(h.nonzero (Pi.single i 1) i).mpr (by simp),?_⟩
  funext j
  by_cases hij : j = i
  · subst j
    simp
  rw [(h.zero _ _).mpr (by simp [hij])]
  simp [hij]

end Chart
end GI.Height.OuterBudget.Symp
