module

public import Isomorphism.LogSquared.FrameRAM.Column
public import Isomorphism.LogSquared.FrameRAM.StackInjective

@[expose] public section

/-! # Any displayed matrix unit retains the column space at its natural cost -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM.Node.Column

open GI.FiniteAlgebra Module GI.LogSquared.Positions.Mixed
open scoped GI.LogSquared.Positions.Mixed.Stack

variable {F V : Type} [Field F] [AddCommGroup V] [Module F V] {k : ℕ}

private abbrev putColumn (b : Fin k) : V →ₗ[F] Stack.Rows F V k :=
  LinearMap.smulRightₗ ((Pi.basisFun F (Fin k)).coord b)

private theorem readColumn (b : Fin k) (v : V) :
    putColumn (F := F) b v (Pi.basisFun F (Fin k) b) = v := by
  change (Pi.basisFun F (Fin k)).coord b (Pi.basisFun F (Fin k) b) • v = v
  simp

private theorem matrixColumn (a b : Fin k) (x : Stack.Rows F V k) :
    operator (Stack.matrices F k) _ (finProdFinEquiv (a,b)) x =
      putColumn b (x (Pi.basisFun F (Fin k) a)) := by
  change x.comp (Stack.matrices F k (finProdFinEquiv (a,b))) = _
  apply (Pi.basisFun F (Fin k)).ext
  intro j
  rw [LinearMap.comp_apply,Stack.matrices,Basis.reindex_apply,Equiv.symm_apply_apply,
    Basis.end_apply_apply]
  change x (if b = j then Pi.basisFun F (Fin k) a else 0) =
    (Pi.basisFun F (Fin k)).coord b (Pi.basisFun F (Fin k) j) • _
  by_cases h : b = j <;> simp [h]

private theorem cyclicMem (x z : Stack.Rows F V k) :
    z ∈ rowSpan F (cyclicRows (Stack.matrices F k) x) ↔
      ∃ u : End F (Fin k → F), x.comp u = z := by
  rw [cyclicRows, Coordinates.rowSpan_image, Coordinates.spans, Submodule.map_top,
    LinearMap.mem_range]
  rfl

private theorem sliceRange (a b : Fin k) (x : Stack.Rows F V k) :
    slice (Stack.matrices F k) (finProdFinEquiv (a,b)) x =
      LinearMap.range ((putColumn b).comp x) := by
  apply le_antisymm
  · rintro _ ⟨z,hz,rfl⟩
    obtain ⟨u,rfl⟩ := (cyclicMem x z).mp hz
    exact ⟨u (Pi.basisFun F (Fin k) a),(matrixColumn a b (x.comp u)).symm⟩
  rintro _ ⟨w,rfl⟩
  let u : End F (Fin k → F) := putColumn a w
  refine ⟨x.comp u,(cyclicMem x _).mpr ⟨u,rfl⟩,?_⟩
  rw [matrixColumn,LinearMap.comp_apply,show u (Pi.basisFun F (Fin k) a) = w from readColumn a w]
  rfl

private theorem cyclicLe (x y : Stack.Rows F V k) (h : x.range ≤ y.range) :
    rowSpan F (cyclicRows (Stack.matrices F k) x) ≤ rowSpan F (cyclicRows (Stack.matrices F k) y) := by
  obtain ⟨r,hr⟩ := y.rangeRestrict.exists_rightInverse_of_surjective y.range_rangeRestrict
  intro z hz
  obtain ⟨u,rfl⟩ := (cyclicMem x z).mp hz
  let q := (Submodule.inclusion h).comp x.rangeRestrict
  exact (cyclicMem y _).mpr ⟨r.comp (q.comp u),LinearMap.ext fun w =>
    congrArg Subtype.val (LinearMap.congr_fun hr (q (u w)))⟩

theorem matrix [Module.Finite F V] (k : ℕ) :
    Thin (Stack.matrices F k) (Stack.Rows F V k) where
  reflects i x y h := by
    obtain ⟨⟨a,b⟩,rfl⟩ := finProdFinEquiv.surjective i
    rw [sliceRange,sliceRange,LinearMap.range_comp,LinearMap.range_comp] at h
    have inj : Function.Injective (putColumn (F := F) (V := V) b) := by
      intro v w e
      simpa only [readColumn] using LinearMap.congr_fun e (Pi.basisFun F (Fin k) b)
    have e := Submodule.map_injective_of_injective inj h
    exact le_antisymm (cyclicLe x y e.le) (cyclicLe y x e.ge)
  size i x := by
    obtain ⟨⟨a,b⟩,rfl⟩ := finProdFinEquiv.surjective i
    have h : LinearMap.range (operator (Stack.matrices F k) (Stack.Rows F V k)
        (finProdFinEquiv (a,b))) ≤ LinearMap.range (putColumn b) := by
      rintro _ ⟨y,rfl⟩
      exact ⟨_,(matrixColumn a b y).symm⟩
    rw [sliceRange,show finrank F (Stack.Rows F V k) =
      finrank F (Fin k → F) * finrank F V from Stack.charge (Fin k → F)]
    exact Nat.mul_le_mul (LinearMap.finrank_range_le _)
      ((Submodule.finrank_mono h).trans (LinearMap.finrank_range_le _))

end GI.LogSquared.FrameRAM.Node.Column
end

