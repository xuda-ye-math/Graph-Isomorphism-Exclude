module

public import GIReduce.LogSquared.Positions.TreeDualImageSections

@[expose] public section

/-!
# Transport a simple split endpoint to its actual image with its whole reply
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Passive
namespace DualAxis
open GI.Vector.Source GI.Linear GI.RadicalFree Subgroup
open GI.Abelian.Heavy.Normalizer
open scoped GI.Linear

open GI.Service GI.FiniteAlgebra GI.FiniteAlgebra.Transport
variable {G H X Y : Type} [Group G] [Group H] {p d n : ℕ} [Fact p.Prime] {α : Type}
    (j : Cyclic (ZMod p) G d α) (D : Domain G X) (E : Domain H Y) (f : G →* H)
    (hs : SplitAction j.task.action (f.comp j.incl) n) (hi : simpleJob j)

include hs hi in
theorem endpoint_descends : scalarFibre j.task (f.comp j.incl).rangeRestrict := by
  intro k hk
  rw [MonoidHom.ker_rangeRestrict] at hk
  exact split_fibre _ j.task hs hi k hk

variable [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [DecidableEq G] [DecidableEq H]

def splitEndpoint : Cyclic (ZMod p) H d α :=
  fibreImage j D E f (endpoint_descends j f hs hi)

end DualAxis
end Passive

end Mixed
end GI.LogSquared.Positions
end

