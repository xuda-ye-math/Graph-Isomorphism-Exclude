module

public import GIReduce.Bound.Ordinary.Enlarge.Small.Tags

@[expose] public section

/-!
# A local-only split for the stage table

When the original action already has fewer points, retain it
unchanged. The local degree is at most both the old degree and
twice the row bound, so the packet encoding remains valid even
on a singleton row with a zero-degree top.
-/

namespace GI.Faithful.Linked.Input.CompactRows

open GI.Faithful.Ordinary GI.Faithful.Ordinary.Table.Local

variable {G Q : Type} [Group G] [Group Q] {d m s k n a l : ℕ} {t : Input d m s k n G Q}
    (C : t.CompactRows a)

variable (i : Fin k) (z : GeneratorCoset (t.S.isotropy i))
    (hp : GammaHat d t.S.points.toPerm.range)

def tagSplit : Split (t.markedNumber i z hp) :=
  if h : C.degree i ≤ s+n then
    Split.allLocal _ (C.read i z) (C.read_injective i z) h
  else
    Split.allLocal _ (t.tagAction i z) (t.tagAction_injective i z) le_rfl

theorem tag_degree : (C.tagSplit i z hp).t ≤ 2*a := by
  unfold tagSplit
  split
  · exact C.small i
  rename_i h
  exact (Nat.le_of_not_ge h).trans (C.small i)

theorem tag_log : Nat.clog 2 (Nat.card (C.tagSplit i z hp).top.range) = 0 := by
  unfold tagSplit
  by_cases h : C.degree i ≤ s+n
  · rw [dite_eq_left h]
    exact Split.allLocal_log _ _ _ _
  rw [dite_eq_right h]
  exact Split.allLocal_log _ _ _ _

end GI.Faithful.Linked.Input.CompactRows
