module

public import Isomorphism.LogSquared.FrameRAM.ColumnRank

@[expose] public section

/-! # The two ordered lists of a comparison and the use of the inverse lift -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.Auxiliary.SingleExponential BasisRAM
open Blocks Blocks.Motion Blocks.Sections
namespace Bands
variable {p : ℕ} [Fact p.Prime] {A G : Type} [Ring A] [Group G]
    [Algebra (ZMod p) A] {M : Layer A (ZMod p) G}
namespace Data
variable (d : Data M) {N : Subgroup G} [N.Normal]
    (P : Motion.Presentation p M.action.twist N) (j : Fin P.n)
local notation "R" => Multiplicity.realizeOn M P d.basis
local notation "X" => piece M M.left
local notation "Y" => piece M M.right

abbrev profile := ((R).data X Y).profile (ZMod p)

abbrev firstRows : List (Motion.band M) := d.within M.left M.point M.cyclic
abbrev lastRows : List (Motion.band M) := d.within M.right M.target M.cyclic'

abbrev carried (g : G) := d.lastRows.map ((bandAction M).act g⁻¹)
abbrev destination (M : Layer A (ZMod p) G) (g : G) := (bandAction M).move (piece M M.right) g⁻¹

theorem first_span :
    rowSpan (ZMod p) d.firstRows = (X).restrictScalars (ZMod p) :=
  d.within_span M.left M.point M.cyclic

theorem last_span :
    rowSpan (ZMod p) d.lastRows = (Y).restrictScalars (ZMod p) :=
  d.within_span M.right M.target M.cyclic'

theorem carried_span (g : G) :
    rowSpan (ZMod p) (d.carried g) = (destination M g).restrictScalars (ZMod p) :=
  ColumnRows.moved (U := bandAction M) Y d.lastRows d.last_span g⁻¹

def matchup (g : G) (he : (R).rank j (destination M g) = (R).rank j X) :
    Comparison (P.D.K j) (P.localGroup j) ((R).copies j) (P.d j) ((R).rank j X) :=
  Adjust.rebase ((R).comparison X (destination M g) j he)
    (Multiplicity.frameBasis M P d.basis j X d.firstRows d.first_span rfl)
    (Multiplicity.frameBasis M P d.basis j (destination M g) (d.carried g) (d.carried_span g) he)

theorem matchup_eq (g : G) (he : (R).rank j (destination M g) = (R).rank j X) :
    (d.matchup P j g he).request = ((R).comparison X (destination M g) j he).request :=
  Adjust.same _ _ _

end Data
end Bands

end GI.LogSquared.FrameRAM
end
