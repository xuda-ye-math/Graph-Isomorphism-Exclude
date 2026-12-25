module

public import Isomorphism.LogSquared.FrameRAM.MultiplicityEncoding

@[expose] public section

/-! # Install the ordered band chart in the grade request without changing the quotient enumeration -/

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
    {P : Motion.Presentation p M.action.twist N} (R : ArrayChart (bandAction M) P)

variable [Finite G] (check : G → Bool) (ok : ∀ g, check g = true ↔ g ∈ N)
    (s : List G) (cap : ℕ) (hs : listGroup s = ⊤) (hc : N.index ≤ cap)

include R hs hc in
def install : Sections.Coordinates M N check ok s cap := by
  letI : ∀ i j, DecidableEq (Iso P.D i j) := fun _ _ => Classical.typeDecidableEq _
  let X := piece M M.left
  let Y := piece M M.right
  exact {
    F := ZMod p
    I := Fin P.n
    D := P.D
    M := R.data X Y
    coord := R.coord
    embeds := fun i => embedsAt M R i M.cyclic
    l := List.finRange P.n
    allI := List.mem_finRange
    nodup := List.nodup_finRange _
    X := Submodule A (Motion.band M)
    ρ := (bandAction M).spaces
    x := R.parts X
    y := R.parts Y
    shape := R.parameters X Y
    encoding := encodeBand M R
    sites := R.site X Y _ _ _ (Sections.Scan.section_ok N check ok s cap hs hc) }

end Multiplicity

end GI.LogSquared.FrameRAM
end
