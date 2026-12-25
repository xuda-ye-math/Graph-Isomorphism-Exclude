module

public import Isomorphism.LogSquared.LeafRAM.Labels

@[expose] public section

/-! # The table answer retains precisely the information needed for correction -/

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
open GI.FiniteAlgebra GI.Vector.Affine
open GI.RAM.First.Quartic.Inflation.Affine
open GI.Vector.Coordinates.Decompose.Effective

open GI.FiniteAlgebra.Transport GI.Vector.Affine.Frame.Coordinate
open GI.Vector.Coordinates

namespace Boundary
variable (y : ChiefJob) (q : y.N.VectorPair)

theorem bounds :
    q.solutions ⊆ (y.input q).solutions ∧
    (y.input q).solutions ⊆ y.N.projectiveSet q.source q.target := by
  let _ := y.N.dimension_pos_iff.mp y.D.positive
  let _ := Fintype.ofFinite (Native.Whole y.D y.covers y.main (orbits y.D))
  have he := (Physical.solutions y.D y.covers y.main q y.localEntries).trans
    (MatchTable.solutions (joined y.D y.covers y.main) q y.localEntries)
  exact ⟨(MatchTable.includes (joined y.D y.covers y.main) q).trans he.ge,
    he.le.trans (MatchTable.projective (joined y.D y.covers y.main) q)⟩

/-- Correct first and shorten the resulting answer on the original faithful
domain. There is no bound on the length of the supplied generator list. -/
theorem correct (a : y.N.Raw) (ha : answers a = (y.input q).solutions) :
    q.Good (adjust y.D.simple q a).data :=
  adjust_good y.D.simple q a ((bounds y q).1.trans ha.ge) (ha.le.trans (bounds y q).2)

end Boundary

end GI.LogSquared.Wide.Wire.LeafPlay
end
