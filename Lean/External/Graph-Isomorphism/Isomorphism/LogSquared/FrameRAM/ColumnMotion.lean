module

public import Isomorphism.LogSquared.FrameRAM.ColumnPoint
public import Isomorphism.LogSquared.FrameRAM.ColumnInstalled

@[expose] public section

/-! # Each entry of a corrected action is a single selected band entry -/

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


variable {n : ℕ} (b : Basis (Fin n) (ZMod p) (Motion.band M)) (j : Fin P.n)
attribute [local instance] via tower

local notation "R" => realizeOn M P b
local notation "T" => ArrayChart.twisted (realizeOn M P b) j

theorem single {K V : Type} [Field K] [AddCommGroup V] [Module K V] {m : ℕ}
    (a : Basis (Fin m) K V) (r : Fin m) : a.equivFun (a r) = Pi.single r 1 := by
  funext i
  simp only [Basis.equivFun_self,Pi.single_apply,eq_comm]

abbrev representation := Twisted.projective (Adjust.correction T 0) 0

theorem motion_entry (g : P.localGroup j) (r l : Fin ((R).copies j)) :
    let x := native P.D.K P.d (Motion.band M) j b r
    let y := (bandAction M).act g.val x.val
    let u := Adjust.column T 0 g
    (representation M P b j).act g (Pi.single r 1) l =
      arrays P.D.K P.d (Motion.band M) b y j l u := by
  let x := native P.D.K P.d (Motion.band M) j b r
  have e : coord P.D.K P.d (Motion.band M) j b x = Pi.single r 1 := by
    exact single (native P.D.K P.d (Motion.band M) j b) r
  have hx : place P.D.K P.d (Motion.band M) j 0 x = x.val := x.property
  have h := motion M P b j g x
  dsimp only at h
  rw [e,hx] at h
  exact congrFun h l

end Multiplicity

end GI.LogSquared.FrameRAM
end
