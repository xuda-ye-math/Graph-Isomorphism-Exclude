module

public import Isomorphism.LogSquared.CoordinateRAM.PointCutSignal

@[expose] public section

/-! # Construct the kernel scan from letter tests and the subset bound -/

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

open GI.Position.Equalizer GI.Position.Batches GI.LogSquared.Positions.Mixed.Chart
open GI.RAM.First.Quartic.LabelScheme GI.RAM.QuarticProjection
open GI.RAM.First.Affine.Chart
attribute [local instance] pointType ambientEq
namespace CutRow
variable {b : α → CutRow}

namespace Display
variable (h : Display Γ b) (c : Colors Γ (fun i => (b i).a))
include h c

theorem belongs (g : ∀ i, (b i).stab)
    (hg : Scan.Table Γ (fun i => (b i).u (g i))) :
    Num Γ (fun i => bit (g i ∈ (b i).H)) := by
  let n := fun i => Fintype.card (b i).a.X
  have inc : Inclusion Γ (Γ.bindFin n) Sigma.fst := ⟨some,fun _ _ => rfl⟩
  have u : Scan.Table Γ (fun i => (b i).turnAt (g i)) :=
    h.names.toLengths.outerTable (fun i => (b i).inclusion (g i)) hg
  have t := (h.pull inc).testBit (c.pull inc) Sigma.snd (Num.finIndex Γ n)
    (fun z => g z.1) (u.liftFin n)
  exact (bit_forall (q := fun i k => (b i).testPlace (g i) k)
    h.names.toLengths.places t).congr fun i => congrArg bit (propext ((b i).test_iff (g i)).symm)

theorem scanCut (cap : ∃ m, Num Γ m ∧ ∀ i, 2 ^ Fintype.card (b i).a.X ≤ m i) :
    ScanCut Γ b where
  toDisplay := h
  cap := cap
  belongs inc := (h.pull inc).belongs (c.pull inc)

end Display

end CutRow

end PointBoard

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
