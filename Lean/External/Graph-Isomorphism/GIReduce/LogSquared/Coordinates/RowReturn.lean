module

public import GIReduce.LogSquared.Coordinates.RowDomain

@[expose] public section

/-!
# Lifted comparisons in the original restricted subgroup and their kernel lists
-/

namespace GI.LogSquared.Coordinates
open GI.FiniteAlgebra GI.Vector.Coordinates Module Submodule
open GI.LogSquared.Classical GI.LogSquared.Classical.Natural GI.LogSquared.Classical.Twist.Data

variable {E V : Type} [Field E] [AddCommGroup V] [Module E V]

noncomputable section
open GI.Vector.Affine GI.LogSquared.Models

namespace Native

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d} {C : N.Chief}

open Equiv GI.Vector.Source
variable [Nontrivial N.V] [DecidableEq P]

namespace Row
variable (R : Row C)

variable (c : CoverFacts) (main : GI.CFSG)
    (O : SlotOrbit C.activePerm)

variable [Fintype (Whole C c main O)] (s : List R.group) (hs : listGroup s = R.limit c main O)

variable (D : R.atlas c main O s hs)

theorem degree_paid (d m : ℕ) : degree d m ≤ GI.LogSquaredBudget 1024 770 m d := by
  apply le_trans _ (Cutoff.expense d m)
  rw [pow_add]
  exact Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le

abbrev pairing := D.paired (R.originalPerm c main O) (R.original_faithful c main O)
    (R.φ c main O s hs) (R.inside c main O s hs)

theorem restored : listGroup (R.pairing c main O s hs D).kernel = (R.φ c main O s hs).ker :=
  D.paired_exact _ _ _ _ (R.inside_top c main O s hs)

theorem restored_size :
    (R.pairing c main O s hs D).kernel.length ≤ s.length +
      (degree d N.action.weight + Fintype.card P) * (Fintype.card P + degree d N.action.weight) := by
  have he : (R.inside c main O s hs).length = s.length := by
    rw [inside,GI.FiniteAlgebra.Transport.asMembers,List.length_map,List.length_attach]
  exact (D.paired_size (R.originalPerm c main O) (R.original_faithful c main O)
    (R.φ c main O s hs) (R.inside c main O s hs) (R.linear c main O _)).trans
    (Nat.add_le_add_right he.le _)

def compare {b : ℕ} (test : (R.tableAt c main O s hs).ambient → Prop)
    (ans : Dispatch.Result (Atlas.hits (R.above c main O s hs D)
      (test ∘ D.projection)) 0 b) :
    Dispatch.Result {g | test (R.φ c main O s hs g)} 0 b :=
  D.compare (R.originalPerm c main O) (R.original_faithful c main O)
    (R.φ c main O s hs) (R.inside c main O s hs) (R.inside_top c main O s hs) test ans

end Row

end Native
end

end GI.LogSquared.Coordinates

