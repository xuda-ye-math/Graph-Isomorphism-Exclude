module

public import GIReduce.LogSquared.Positions.TreeDualImageGenerators

@[expose] public section

/-!
# Turn every packet into a comparison on the full preimage with unchanged dimension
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
open Module GI.FiniteAlgebra GI.FiniteAlgebra.Transport GI.Service Function
variable {G H L X Y Z : Type} [Group G] [Group H] [Group L]
    [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z]
    [DecidableEq G] [DecidableEq H] [DecidableEq L]
    (U : Domain G X) (D : Domain H Y) (E : Domain L Z)
    (π : G →* H) (η : L →* H) (he : Surjective η) (s : Seeds G) (u : Seeds L)

include he in
def inflationSeeds : Seeds (bridge π η) := by
  let A := bridgeDomain π η U E
  let _ := Finite.of_injective _ A.faithful
  let l := fullList _ _ (inflationRows_eq D E π η he s u)
  refine ⟨A.reduce l, (A.reduce_eq l).trans (fullList_eq _ _ _), ?_⟩
  exact (compressWith_order A.member_iff l).trans (Subgroup.card_le_card_group _)

section
variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Finite F] [Algebra (ZMod p) F]
    (q : Cut.Packet F π)

include he in
def imageJob :
    Cyclic (ZMod p) L (Cut.packetSize q p) (Stack.Reply (Cut.hit q)) := by
  let t := fibreImage (Cut.packetJob q p) U D π (Cut.packet_scalar q p)
  let _ : DecidableEq t.H := t.injective.decidableEq
  let a := inflationSeeds (endpointDomain t D) D E t.incl η he t.seeds u
  exact inflateJob D η he t a

end

end DualAxis
end Passive

end Mixed
end GI.LogSquared.Positions
end

