module

public import GIReduce.LogSquared.Positions.TreePassiveLocks

@[expose] public section

/-!
# Produce compact generating lists inside both recursive groups
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Passive
open GI.LogSquared.Positions.Mixed.Blocks Blocks.Sections
variable {A k G : Type} [Ring A] [Field k] [Algebra k A] [Group G]
    {p : Layer A k G} {b : ℕ} (t : Presentation p b)

structure Seeds (H : Type) [Group H] where
  entries : List H
  top : listGroup entries = ⊤
  short : 2^entries.length ≤ Nat.card H

def lockSeeds (i : t.I) : Seeds (upstairs t.D i t.π) := by
  let _ := t.eqG
  let _ := Finite.of_injective _ t.domain.faithful
  let s := compressWith t.domain.member (lockLifts t i)
  have hs : listGroup s = upstairs t.D i t.π :=
    (listGroup_compressWith t.domain.member_iff _).trans (lockLifts_eq t i)
  refine ⟨Service.fullList _ s hs,Service.fullList_eq _ s hs,?_⟩
  rw [Service.fullList,Service.liftList_length]
  have he : 2^s.length ≤ Nat.card (listGroup s) := compressWith_order t.domain.member_iff _
  rwa [hs] at he

def tailSeeds (c : GeneratorCoset G) : Seeds (Tail.group c) := by
  let _ := t.eqG
  let _ := Finite.of_injective _ t.domain.faithful
  exact ⟨Tail.gens c t.domain.member_iff,Tail.top c t.domain.member_iff,
    Tail.length c t.domain.member_iff⟩

end Passive

end Mixed
end GI.LogSquared.Positions
end

