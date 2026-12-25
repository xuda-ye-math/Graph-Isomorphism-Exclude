module

public import Isomorphism.LogSquared.FrameRAM.AdjustGrid

@[expose] public section

/-! # A lifted diagonal unit supplies the full test grid for the local correction -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

namespace Adjust
open Blocks Blocks.Motion
variable {p : ℕ} [Fact p.Prime] {A G : Type} [Ring A] [Group G]
    {N : Subgroup G} [N.Normal]
    {Z : Type} [AddCommGroup Z] [Module A Z] [Module (ZMod p) Z]
    {U : Sections.Cover A (ZMod p) G Z} {P : Presentation p U.twist N}
    (R : ArrayChart U P) (j : Fin P.n)

theorem diagonal (g : P.localGroup j) (x : A) (t : Fin (P.d j))
    (hx : P.coefficient j x = Matrix.single t t 1) (r s : Fin (P.d j)) :
    project P.chart (U.twist g.val x) j r s =
      (R.twisted j).twist g (Matrix.single t t 1) s r := by
  change (P.coefficient j (U.twist g.val x)) s r =
    (P.rightTwist j g (Matrix.single t t 1)) s r
  rw [← hx,Presentation.right_apply]

end Adjust

end GI.LogSquared.FrameRAM
end
