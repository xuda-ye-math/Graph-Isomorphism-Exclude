module

public import GIReduce.LogSquared.Positions.BlockCoordinates

@[expose] public section

/-!
# Cap and membership for the quotient of each successive source stabilizer
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Blocks
namespace Sections
open Module Discrepancy FrameTree.Levels Coupling
variable {A k G : Type} [Ring A] [Field k] [Algebra k A] [Group G]

variable {P : Type} [Fintype P] [DecidableEq P] [DecidableEq G] (N : Subgroup G)
    [N.Normal] (D : GI.Service.Domain G P) (xs : List G) (hx : listGroup xs = N)

def memberAt (L : Subgroup G) (g : L) := D.member xs g.val

omit [N.Normal] in
include hx in
theorem memberAt_iff (L : Subgroup G) (g : L) :
    memberAt D xs L g ↔ g ∈ N.subgroupOf L := by
  rw [memberAt,D.member_iff,hx,Subgroup.mem_subgroupOf]

variable {cap b : ℕ}

def Bounds (N : Subgroup G) [N.Normal] (cap b : ℕ) : Prop :=
  ∀ L : Subgroup G, Nat.card (L ⧸ N.subgroupOf L) ≤ cap ∧
    Periods (L ⧸ N.subgroupOf L) b

include hx in
abbrev Required (c : GeneratorCoset G) (p : Layer A k (Tail.group c)) (cap : ℕ) :=
  Coordinates p (N.subgroupOf (Tail.group c)) (memberAt D xs _) (memberAt_iff N D xs hx _)
    (Tail.gens c D.member_iff) cap

variable [Finite G] (bound : Bounds N cap b)
    (c : GeneratorCoset G) (p : Layer A k (Tail.group c))

include bound in
def install (a : Required N D xs hx c p cap) : Presentation p b :=
  a.install (D.restrict (Tail.group c)) (Tail.top c D.member_iff)
    (by rw [Subgroup.index_eq_card]; exact (bound _).1) (bound _).2

include bound in
theorem enumeration (a : Required N D xs hx c p cap) :
    (install N D xs hx bound c p a).s.length ≤ cap ∧
      (install N D xs hx bound c p a).kernel.length ≤ Fintype.card P ^ 2 := by
  constructor
  · change (Scan.values _ _ _ _ _).length ≤ cap
    rw [Scan.values,List.length_map]
    apply (tails_spec _ _ _ _ _ (Tail.top c D.member_iff) _).1
    rw [Subgroup.index_eq_card]
    exact (bound _).1
  · exact (D.restrict _).reduce_bound _

end Sections

end Blocks

end Mixed
end GI.LogSquared.Positions
end

