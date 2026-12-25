module

public import GIReduce.LogSquared.Positions.TreeCutCornerRecover

@[expose] public section

/-!
# Split rows into leading and trailing arrays compatibly with right multiplication
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Cut
open Module GI.FiniteAlgebra MulOpposite
variable {A F : Type} [Ring A] [Field F]
variable {J : Type} [DecidableEq J] (b : J → RingFrame F)
variable (s : ∀ i, Pivot (b i)) (i : J)
variable (Y : Type) [AddCommGroup Y] [Module (frameRing b) Y]

abbrev parts := Arrays (b i).E (b i).R (b i).W (pinSpace b s i Y)

def splitRow : (cols (b i) →ₗ[(b i).E] pinSpace b s i Y) ≃ₗ[(b i).E] parts b s i Y :=
  (LinearMap.coprodEquiv (b i).E).symm

def allParts : Y →+ (∀ j, parts b s j Y) where
  toFun y j := splitRow b s j Y (allRows b s Y y j)
  map_zero' := by
    funext j
    rw [map_zero]
    exact map_zero _
  map_add' y z := by
    funext j
    rw [map_add]
    exact map_add _ _ _

theorem parts_mul (a : frameRing b) (y : Y) :
    allParts b s Y (a • y) i = columnEffect (a i) (allParts b s Y y i) := by
  let u := splitRow b s i Y
  change u (allRows b s Y (a • y) i) =
    u ((u.symm (u (allRows b s Y y i))).comp (a i).unop)
  rw [u.symm_apply_apply]
  exact congrArg u (LinearMap.ext (row_mul b s i Y a y))

theorem parts_bijective [Fintype J] : Function.Bijective (allParts b s Y) := by
  constructor
  · intro x y h
    exact (rows_bijective b s Y).1 (funext fun j => (splitRow b s j Y).injective
      (congrFun h j))
  intro m
  obtain ⟨y,he⟩ := (rows_bijective b s Y).2 (fun j => (splitRow b s j Y).symm (m j))
  refine ⟨y, funext fun j => ?_⟩
  change splitRow b s j Y (allRows b s Y y j) = m j
  rw [he]
  exact (splitRow b s j Y).apply_symm_apply _

end Cut

end Mixed
end GI.LogSquared.Positions
end

