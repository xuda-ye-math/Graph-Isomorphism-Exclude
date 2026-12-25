module

public import Isomorphism.LogSquared.LeafRAM.Across
public import Isomorphism.LogSquared.LeafRAM.Labels

@[expose] public section

/-! # Evaluate an exact transition between two quotient coordinates -/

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

open SampleChart

theorem crossWord {y : α → ChiefJob} (h : ChartData Γ y)
    (i j : ∀ b, Index (y b)) (hi : Num Γ (fun b => (i b).val))
    (hj : Num Γ (fun b => (j b).val)) (g : ∀ b, (y b).N.G)
    (hg : Scan.Table Γ (fun b => (y b).act (g b)))
    (sends : ∀ b, (CoordinatePlay.family (y b)).labels.act (atRow (y b) (i b)) (g b) =
      atRow (y b) (j b))
    (v : ∀ b, rowSpace (y b) (i b))
    (hv : Word Γ (fun b => encode (y b) (i b) (v b))) :
    Word Γ (fun b => encode (y b) (j b)
      ((CoordinatePlay.family (y b)).transfer (g b) (sends b) (v b))) := by
  obtain ⟨s,t⟩ := readProjectors y h i hi
  obtain ⟨u,w⟩ := readProjectors y h j hj
  have mat := (layers h).fourthActionMatrix g hg
  apply (applyAcross h i j s t u w (fun b => (y b).N.fourthAction.act (g b)) mat v hv).congr
  intro b
  exact congrArg (encode (y b) (j b))
    (across_eq (y b).D (y b).covers (y b).main (atRow (y b) (i b)) (atRow (y b) (j b))
      (s b) (g b) (sends b) (v b))

end GI.LogSquared.Wide.Wire.LeafPlay
end
