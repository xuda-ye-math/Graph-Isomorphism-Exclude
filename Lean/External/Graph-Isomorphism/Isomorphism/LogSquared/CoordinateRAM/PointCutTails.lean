module

public import Isomorphism.LogSquared.CoordinateRAM.PointCutKernel

@[expose] public section

/-! # Scan the observation kernel in the original coset order -/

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

namespace ScanCut
variable (h : ScanCut Γ b)
include h

theorem lists :
    PermList Γ (fun i => (b i).reps.map (b i).u) ∧
    PermList Γ (fun i => (b i).kernel.map (b i).u) := by
  obtain ⟨m,hm,le⟩ := h.cap
  let _ : ∀ i, Finite (b i).a.upper := fun i => (b i).a.upper_finite
  let K := fun i => (b i).H
  let u := fun i => (b i).u
  let s := fun i => (b i).stable
  let t := fun i => (b i).testKernel
  have ok := fun i => (b i).kernel_iff
  have bound := fun i => (b i).allowed (le i)
  have hn := Cap.fixed_power hm 6
  have hs := h.toDisplay.stabilizers
  constructor
  · apply Word.congr (Solvable.Selection.tails_word K u s t ok h.names.total hn hs bound h.equal)
    exact fun i => congrArg (Codec.permutation _).list.put
      (congrArg (List.map (u i)) ((b i).sameCut (bound i)).1)
  · apply Word.congr (Solvable.Selection.small_word K u s t ok h.names.total hn hs bound h.equal)
    exact fun i => congrArg (Codec.permutation _).list.put
      (congrArg (List.map (u i)) ((b i).sameCut (bound i)).2)

end ScanCut

end CutRow

end PointBoard

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
