module

public import Isomorphism.LogSquared.FrameRAM.ColumnRefit

@[expose] public section

/-! # Use the refitted sites throughout the grade presentation -/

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
    (P : Motion.Presentation p M.action.twist N)
local notation "R" => Multiplicity.realizeOn M P d.basis
local notation "X" => piece M M.left
local notation "Y" => piece M M.right

variable [Finite G] (check : G → Bool) (ok : ∀ g, check g = true ↔ g ∈ N)
    (s : List G) (cap : ℕ) (hs : listGroup s = ⊤) (hc : N.index ≤ cap)

def coordinates : Sections.Coordinates M N check ok s cap := by
  letI : ∀ i j, DecidableEq (Iso P.D i j) := fun _ _ => Classical.typeDecidableEq _
  exact { Multiplicity.install M (R) check ok s cap hs hc with
    sites := d.refit P (Sections.Scan.values N check ok s cap) (List.finRange P.n)
      (Sections.Scan.representative N check ok s cap)
      (Sections.Scan.section_ok N check ok s cap hs hc) }

end Data
end Bands

end GI.LogSquared.FrameRAM
end
