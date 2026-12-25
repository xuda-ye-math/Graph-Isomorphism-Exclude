module

public import Isomorphism.LogSquared.CoordinateRAM.PointMatrixRanks

@[expose] public section

/-! # Read either variance of a fixed-letter test at a marked row -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.LogSquared.Coordinates GI.LogSquared.Coordinates.Native
open GI.FiniteAlgebra GI.Vector.Coordinates GI.Vector.Source GI.Vector.Affine
open GI.LogSquared.Models
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open RowPoints
open scoped _root_.Classical

namespace PositionTape


namespace Branch
variable {b : α → Branch}

open GI.Position.Equalizer GI.Position.Batches.Mixed
open GI.RAM.Quartic


open PrefixRead PointBoard

def NaturalMatrices (Γ : Formula.Context α) (b : α → Branch) :=
  ∀ x : ∀ i, (b i).z.C.activeSlots, Spectral.At Γ (fun i => (b i).z.slots) x →
    (∀ i, ¬compress (b i).z.C (x i)) →
    ∀ {k m : α → ℕ}, Num Γ k → Num Γ m → ∀ t : Bool,
    Num Γ (fun i => bit (selectedMatrix (b i).z.C ((b i).z.O.embed ((b i).z.O.kind (x i)))
      (k i) (m i) t))

theorem indexedTest (s : Selected Γ b) (read : NaturalMatrices Γ b)
    (j : ∀ i, (b i).HeavySite)
    (hj : Num Γ (fun i => ((b i).board.numberAt (j i).val).val))
    {k m : α → ℕ} (hk : Num Γ k) (hm : Num Γ m) (t : Bool) :
    Num Γ (fun i => bit (chartTest ((b i).board.localChart (j i)) (k i) (m i) t)) := by
  have p : Num Γ (fun i => ((b i).spot (j i)).val) := hj.congr (fun _ => rfl)
  apply (read _ (activeSource s j p) (fun i => ((b i).isMarked (j i)).2.1) hk hm t).congr
  intro i
  exact congrArg (fun f : ℕ → ℕ → Bool → Prop => bit (f (k i) (m i) t))
    ((b i).site_matrix (j i)).symm

end Branch
end PositionTape

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
