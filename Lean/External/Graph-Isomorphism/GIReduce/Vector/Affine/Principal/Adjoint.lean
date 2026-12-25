module

public import GIReduce.Vector.Affine.Principal.LayerRows
public import GIReduce.Vector.Affine.Principal.Below

@[expose] public section

/-!
# Passing the layer search to the adjoint action

The adjoint action is taken on the original operator algebra. Its
kernel on any subgroup consists exactly of the elements acting by
commutant scalars. The permutation cover is unchanged.
-/

namespace GI.Vector.Affine.Frame

open GI.FiniteAlgebra Module

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d}

variable (N)

def adjointFrame :=
  let _ : Finite N.action.operators := Module.finite_of_finite (ZMod p)
  N.change N.action.adjoint (N.action.opCoordinates N.gens N.coords N.generated)
    (fun g hg T => Subtype.ext (N.trivial_conjugate
      ((N.action.left_eq_one g).mpr hg) T.val))

def adjointJob : Job N.adjointFrame where
  f _ := 0
  cocycle _ _ := by rw [map_zero,zero_add]
  target := 0

theorem scalar_iff (g : N.G) :
    g ∈ N.adjointFrame.action.left.ker ↔ N.action.act g ∈ N.action.intertwiners ⊤ := by
  rw [← N.action.commutant_eq N.opBasis]
  change N.action.adjoint.left g = 1 ↔ _
  rw [N.action.adjoint.left_eq_one]
  constructor
  · intro hg
    apply (Subalgebra.mem_centralizer_iff _).mpr
    rintro _ ⟨i,rfl⟩
    exact ((N.action.conjugate_fixed g _).mp
      (congrArg Subtype.val (hg (N.opBasis i)))).symm
  · intro hg T
    exact Subtype.ext ((N.action.conjugate_fixed g _).mpr
      (N.action.commutant_commutes N.opBasis ⟨_,hg⟩ T).symm)

theorem scalar_test (s : List N.G) : N.adjointFrame.linearTest s ↔
    listGroup s ≤ N.adjointFrame.action.left.ker := by
  erw [N.adjointFrame.linearTest_iff]
  exact ⟨fun h g hg => (N.adjointFrame.action.left_eq_one _).mpr (h g hg),
    fun h g hg => (N.adjointFrame.action.left_eq_one _).mp (h hg)⟩

theorem adjoint_degree : N.adjointFrame.dimension ≤ N.dimension ^ 2 := by
  rw [dimension_eq,N.dimension_eq,sq,← Module.finrank_linearMap]
  exact Submodule.finrank_le N.action.operators.toSubmodule

end GI.Vector.Affine.Frame
