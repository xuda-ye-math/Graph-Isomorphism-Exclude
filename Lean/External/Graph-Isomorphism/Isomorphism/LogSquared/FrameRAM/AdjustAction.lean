module

public import Isomorphism.LogSquared.FrameRAM.AdjustFactor

@[expose] public section

/-! # Implement the corrected motion by insertion, ordinary motion and extraction -/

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


theorem run (g : P.localGroup j) (v : Fin (R.copies j) → P.D.K j) (x : Z)
    (hx : R.coord x j = Blocks.place 0 v) :
    (Twisted.projective (correction (R.twisted j) 0) 0).act g v =
      (R.coord (U.act g.val x) j).col (column (R.twisted j) 0 g) := by
  rw [apply,← hx]
  exact congrArg (fun M => Matrix.col M (column (R.twisted j) 0 g)) (R.local_read j g x)

end Adjust

end GI.LogSquared.FrameRAM
end
