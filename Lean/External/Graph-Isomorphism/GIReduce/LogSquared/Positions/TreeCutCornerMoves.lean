module

public import GIReduce.LogSquared.Positions.TreeCutCornerTriangular

@[expose] public section

/-!
# The affine formula in split coordinates for an arbitrary corrected representative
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
variable {G : Type} [Group G]
variable (ρ : G → Y ≃+ Y)
    (hc : ∀ g, ∀ a : frameRing b, ∀ y : Y, ρ g (a • y) = a • ρ g y)
    (hu : ∀ g h, ∃ a : frameRing b, ∀ y, ρ (g*h) y = a • ρ h (ρ g y))
variable (t : G → Triangular (b i).E (b i).R (b i).W) (δ : G → Y)

def triangularRule : RowRule b s i Y G where
  A := {
    left := pinProjective b s i Y ρ hc hu
    right := fun g => (t g).e
    offset := fun g => (allParts b s Y (δ g) i).2 }
  u g := (allParts b s Y (δ g) i).1
  a g := (t g).a
  d g := (t g).d

theorem triangular_move (a : frameRing b) (g : G) (ht : IsTriangle (a i) (t g)) (y : Y) :
    allParts b s Y (a • ρ g y + δ g) i =
      rowFormula b s i Y (triangularRule b s i Y ρ hc hu t δ) (allParts b s Y y i) g := by
  rw [map_add,Pi.add_apply]
  unfold rowFormula rawMove
  apply congrArg (· + allParts b s Y (δ g) i)
  apply Prod.ext
  · apply LinearMap.ext
    intro x
    change allRows b s Y (a • ρ g y) i (x,0) =
      pinEquiv b s i Y (ρ g) (hc g) (allRows b s Y y i ((t g).a.val x,0))
    rw [row_mul,ht.1,rows_commute b s i Y (ρ g) (hc g)]
  apply LinearMap.ext
  intro x
  let L := pinEquiv b s i Y (ρ g) (hc g)
  change allRows b s Y (a • ρ g y) i (0,x) =
    L (allRows b s Y y i (0,(t g).e x)) + L (allRows b s Y y i ((t g).d x,0))
  rw [row_mul,ht.2,rows_commute b s i Y (ρ g) (hc g),← map_add,← map_add]
  simp only [Prod.mk_add_mk,zero_add,add_zero]
  rfl

end Cut

end Mixed
end GI.LogSquared.Positions
end

