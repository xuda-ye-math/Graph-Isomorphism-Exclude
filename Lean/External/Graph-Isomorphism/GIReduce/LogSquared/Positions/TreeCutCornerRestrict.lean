module

public import GIReduce.LogSquared.Positions.TreeCutCornerCover

@[expose] public section

/-!
# A commuting bijection acts on the row space over the block field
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
variable (f : Y ≃+ Y) (hf : ∀ a : frameRing b, ∀ y : Y, f (a • y) = a • f y)

def pinLinear : pinSpace b s i Y →ₗ[(b i).E] pinSpace b s i Y where
  toFun y := ⟨f y.val,show pin b s i 1 • f y.val = f y.val from
    (hf _ _).symm.trans (congrArg f y.property)⟩
  map_add' x y := Subtype.ext (map_add f x.val y.val)
  map_smul' r x := Subtype.ext (hf (pin b s i r) x.val)

def pinEquiv : pinSpace b s i Y ≃ₗ[(b i).E] pinSpace b s i Y := by
  refine LinearEquiv.ofBijective (pinLinear b s i Y f hf) ⟨?_,?_⟩
  · exact fun _ _ h => Subtype.ext (f.injective (congrArg Subtype.val h))
  intro y
  obtain ⟨x,hx⟩ := f.surjective y.val
  have he : pin b s i 1 • x = x := f.injective (by
    rw [hf,hx]
    exact y.property)
  exact ⟨⟨x,he⟩,Subtype.ext hx⟩

theorem rows_commute (y : Y) (x : cols (b i)) :
    allRows b s Y (f y) i x = pinEquiv b s i Y f hf (allRows b s Y y i x) :=
  Subtype.ext (hf (atom b i x (s i).t) y).symm

theorem compressed_scalar (a : frameRing b) :
    pin b s i 1 * a * pin b s i 1 =
      pin b s i ((s i).t ((a i).unop (s i).z)) := by
  rw [pin_one,atom_right,atom_mul]
  rfl

end Cut

end Mixed
end GI.LogSquared.Positions
end

