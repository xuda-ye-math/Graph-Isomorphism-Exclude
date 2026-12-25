module

public import GIReduce.LogSquared.Positions.BlockMotionSite

@[expose] public section

/-!
# Supply every field of the ordered grade coordinate request
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Blocks
namespace Motion

open Sections
variable {p : ℕ} [Fact p.Prime] {A G : Type} [Ring A] [Group G]
    {N : Subgroup G} [N.Normal]
    [Algebra (ZMod p) A] (M : Layer A (ZMod p) G)
    (P : Presentation p M.action.twist N)
local notation "R" => bandChart M P

variable [Finite G] (check : G → Bool) (ok : ∀ g, check g = true ↔ g ∈ N)
    (s : List G) (cap : ℕ) (hs : listGroup s = ⊤) (hc : N.index ≤ cap)

include P hs hc in
def install : Coordinates M N check ok s cap := by
  letI : ∀ i j, DecidableEq (Iso P.D i j) := fun _ _ => Classical.typeDecidableEq _
  let X := piece M M.left
  let Y := piece M M.right
  exact {
    F := ZMod p
    I := Fin P.n
    D := P.D
    M := (R).data X Y
    coord := (R).coord
    embeds := fun i => embeds M P i M.cyclic
    l := List.finRange P.n
    allI := List.mem_finRange
    nodup := List.nodup_finRange _
    X := Submodule A (band M)
    ρ := (bandAction M).spaces
    x := (R).parts X
    y := (R).parts Y
    shape := (R).parameters X Y
    encoding := encoding M P
    sites := (R).site X Y _ _ _ (Scan.section_ok N check ok s cap hs hc) }

end Motion
end Blocks

end Mixed
end GI.LogSquared.Positions
end

