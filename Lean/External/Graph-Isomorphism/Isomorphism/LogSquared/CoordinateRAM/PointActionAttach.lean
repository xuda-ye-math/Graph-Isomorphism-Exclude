module

public import Isomorphism.LogSquared.CoordinateRAM.PointActionActual
public import Isomorphism.LogSquared.CoordinateRAM.PointActionGrid

@[expose] public section

/-! # Attach a numbered product grid to a scanned decomposition scheme -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.FiniteAlgebra GI.Position.Batches.Mixed GI.Vector.Coordinates

namespace SchemeEntry
variable {G X ι H F V : Type} [Field F] [Group G] [Fintype X] [dx : DecidableEq X] [DecidableEq ι]
    {Y : Layout G X ι} [Group H] [AddCommGroup V] [Module F V] {ρ : LinearRight F H V}
    {D : Decomposition ρ} (A : D.Scheme) (a : Pieces.Label A.pieces)
    (S : Slots F Y (A.Slot a))


open Module GI.Vector.Coordinates.Decompose.Effective
variable {l : List D.X} (hl : Listing l)
    (cell : ∀ x, Σ n : ℕ, Basis (Fin n) F (A.Slot a x))
    {m : ℕ} (d : Basis (Fin m) F (A.family.W a))

def grid (g : Y.ambient) : TensorEntry.Grid F where
  X := D.X
  W := A.Slot a
  H := Y.ambient
  M := S.extension
  g := g
  l := l
  hl := hl
  cell := cell
  m := m
  basis := d

theorem grid_eval (g : Y.ambient) (v : A.family.W a) :
    (build A a S).model.act g v = (grid A a S hl cell d g).act v := rfl

end SchemeEntry

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
