module

public import Isomorphism.LogSquared.FrameRAM.AdjustAction

@[expose] public section

/-! # The actual band computation in the ordered multiplicity basis -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.Auxiliary.SingleExponential BasisRAM GI.RAM.Quartic.Elimination
namespace Multiplicity

open Blocks Blocks.Motion Blocks.Sections
variable {p : ℕ} [Fact p.Prime] {A G : Type} [Ring A] [Group G]
    {N : Subgroup G} [N.Normal] [Algebra (ZMod p) A] (M : Layer A (ZMod p) G)
    (P : Presentation p M.action.twist N)


abbrev via := Cut.over (Motion.project P.chart) (Motion.project_surjective P.chart)
  (Motion.band M) (kernel M P)
variable {n : ℕ} (b : Basis (Fin n) (ZMod p) (Motion.band M)) (j : Fin P.n)
attribute [local instance] via tower

theorem motion (g : P.localGroup j) (v : corner P.D.K P.d (Motion.band M) j) :
    let R := realizeOn M P b
    let C := Adjust.correction (R.twisted j) 0
    let u := Adjust.column (R.twisted j) 0 g
    let x := place P.D.K P.d (Motion.band M) j 0 v
    let y := (bandAction M).act g.val x
    let f := coord P.D.K P.d (Motion.band M) j b
    (Twisted.projective C 0).act g (f v) = f (pick P.D.K P.d (Motion.band M) j u y) := by
  let x := place P.D.K P.d (Motion.band M) j 0 v
  refine Adjust.run (realizeOn M P b) j g (coord P.D.K P.d (Motion.band M) j b v) x ?_
  change arrays P.D.K P.d (Motion.band M) b x j = _
  dsimp only [x]
  rw [placed,Pi.single_eq_same]
  rfl

end Multiplicity

end GI.LogSquared.FrameRAM
end
