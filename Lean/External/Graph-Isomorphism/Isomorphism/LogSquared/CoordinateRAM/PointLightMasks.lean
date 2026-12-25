module

public import Isomorphism.LogSquared.CoordinateRAM.PointLightKept

@[expose] public section

/-! # Read both pointwise support masks from a displayed cut -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.LogSquared.Coordinates GI.Position.Batches.Mixed
open GI.FiniteAlgebra GI.FiniteAlgebra.Transport
open GI.RAM.First.Quartic.Inflation.Affine.Mixed

namespace PointBoard
variable {x : α → PointBoard}
open GI.LogSquared.Positions.Mixed.Chart GI.Position.Batches
open GI.RAM.First.Affine.Chart GI.RAM.QuarticProjection
open GI.RAM.First.Quartic.LabelScheme GI.RAM.ShortRead
attribute [local instance] pointType ambientEq

namespace CutRow
variable {b : α → CutRow}


open GI.Position.Equalizer GI.Position.WreathAction

def deck (a : PointBoard) : Cover.Board where
  X := a.X
  d := a.places

abbrev Shown (Γ : Formula.Context α) (x : α → PointBoard) (I : ∀ i, Finset (x i).X) :=
  Cover.Shown Γ (fun i => deck (x i)) I

theorem Display.maskKept (h : Display Γ b) (c : Colors Γ (fun i => (b i).a)) :
    Shown Γ (fun i => (b i).a) (fun i => (b i).a.D.lifted.kept (b i).field) := by
  let n := fun i => Fintype.card (b i).a.X
  have inc : Inclusion Γ (Γ.bindFin n) Sigma.fst := ⟨some,fun _ _ => rfl⟩
  apply Cover.Shown.make h.names.toLengths.places
  exact (h.pull inc).retained (c.pull inc) Sigma.snd (Num.finIndex Γ n)

theorem Display.maskField (h : Display Γ b) :
    Shown Γ (fun i => (b i).a) (fun i => (b i).field) := by
  let n := fun i => Fintype.card (b i).a.X
  have inc : Inclusion Γ (Γ.bindFin n) Sigma.fst := ⟨some,fun _ _ => rfl⟩
  apply Cover.Shown.make h.names.toLengths.places
  exact (h.pull inc).fieldBit Sigma.snd (Num.finIndex Γ n)

end CutRow
end PointBoard

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
