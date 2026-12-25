module

public import Isomorphism.LogSquared.LeafRAM.Input
public import Isomorphism.LogSquared.CoordinateRAM.ExtraCovector
public import Isomorphism.LogSquared.CoordinateRAM.FullLineWords

@[expose] public section

/-! # The transported labels require no external recognition data -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 4400
set_option exponentiation.threshold 4096

namespace GI.LogSquared.Wide.Wire.LeafPlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic
open GI.LogSquared.Wide.Wire.RecoveryPlay GI.LogSquared.Models
open GI.LogSquared.Coordinates GI.LogSquared.Coordinates.Native
open GI.Vector.Source GI.LogSquared.CoreRAM
open GI.Vector.Affine.Frame.Chief
open GI.RAM.Quartic.Aligned.Common

variable {α β : Type} {Γ : Formula.Context α} {Δ : Formula.Context β} {k : ℕ}
variable (main : GI.CFSG) (c : CoverFacts) (pol : PolarFacts)

open GI.RAM.First.Labels CoordinatePlay
attribute [local instance] GI.Vector.Affine.Frame.FourthPower.spaceGroup
  GI.Vector.Affine.Frame.FourthPower.spaceModule
open scoped _root_.Classical

theorem columns : LabelsVisible :=
  labels (sizes (extraVisible (localCounts (countsOfRead readSelectedLines))))
    (movingVisible (outside (lineMotion
      (stationary (countsOfRead readSelectedLines) (minors (entriesOfRead readSelectedLines))))))

variable {x : α → Leaf k}

theorem fromFrame {w : α → Bits}
    (h : Word Γ (fun b => expanded (x b).d (Driver.frame (x b).body ++ w b))) :
    ChartData Γ (fun b => (x b).chart main c pol) ∧ Word Γ w := by
  unfold expanded header at h
  obtain ⟨hp,s⟩ := readNat h
  obtain ⟨hd,s⟩ := readNat s
  obtain ⟨input,tail⟩ := Fields.split s
  exact ⟨read main c pol (x := x) (hp.put.append (hd.put.append input)),tail⟩

end GI.LogSquared.Wide.Wire.LeafPlay
end
