module

public import Isomorphism.LogSquared.CoordinateRAM.PointPairCompare
public import Isomorphism.LogSquared.CoordinateRAM.PointRestoreDisplay
public import Isomorphism.LogSquared.CoordinateRAM.PointVectorLift

@[expose] public section

/-! # Decode both global ranks before comparing the underlying local entries -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.LogSquared.Coordinates GI.Position.Batches.Mixed
open GI.FiniteAlgebra GI.FiniteAlgebra.Transport GI.Vector.Coordinates
open GI.RAM.First.Quartic.Inflation.Affine.Mixed

namespace PointBoard
variable {x : α → PointBoard}
open GI.Position.Equalizer GI.LogSquared.Positions.Mixed.Chart
open GI.RAM.ShortRead PrefixRead RowPoints

namespace Correction
open GI.RAM.Formula
variable [∀ i, Fintype (x i).I]

def vecCode (a : PointBoard) (v : (globalHeavy a.D).Vectors) :=
  ones (Roster.rank a.vectorList v)
def formCode (a : PointBoard) (f : (globalHeavy a.D).Forms) :=
  ones (Roster.rank a.formList f)

theorem pairReader (h : Names Γ x) (s : Sizes Γ x)
    (p : ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
      PairAt Δ (fun i => x (e i))) :
    ReadsPairing (fun i => globalHeavy (x i).D) (fun i => vecCode (x i))
      (fun i => formCode (x i)) Γ := by
  intro β Δ e inc v f hv hf
  obtain ⟨a,b⟩ := (h.pull inc).vectorEntry (s.pull inc) v hv
  obtain ⟨c,d⟩ := (h.pull inc).formEntry (s.pull inc) f hf
  exact (a.iteEq c (p inc (fun i => (v i).1) a b d) (Num.const _ 1)).congr fun i =>
    (x (e i)).pair_compare (v i) (f i)

end Correction

end PointBoard

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
