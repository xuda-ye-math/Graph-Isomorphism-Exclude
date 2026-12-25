module

public import GIMachine.Quartic.Aligned.Joined.Data
public import GIMachine.First.Image.Membership

@[expose] public section

/-!
# Testing a strict rank decrease without writing a group order

For a subcoset of the current packet the enclosed homogeneous subgroup
can only shrink. It has equal rank if and only if every old generator
still belongs to it. This gives one bit by the existing ordered
compression algorithm. The rank remains an analysis quantity.
-/

noncomputable section

namespace GI.RAM.QuarticJoined

open GI.Faithful GI.Faithful.Linked GI.Faithful.Linked.Presented
open First.Image

variable {G Q : Type} [Group G] [Group Q] {d m s k n : ℕ}
    {x : Presented d m s k n G Q} {A B : x.Side} {u : Perm n}

theorem groups_le {Y : Type*} [Group Y] {a b : GeneratorCoset Y}
    (h : a.solutions ⊆ b.solutions) : listGroup a.generators ≤ listGroup b.generators := by
  have he : b.solutions = RightSet (listGroup b.generators) a.rep :=
    rightSet_eq_of_mem (h (mem_rightSet_self _ _))
  rw [he] at h
  exact fun g hg => (mul_mem_rightSet g _ _).mp (h ((mul_mem_rightSet g _ _).mpr hg))

theorem read_le {Y : Type} [Group Y] {t : ℕ} (M : Numbered d t Y)
    (a b : GeneratorCoset Y) :
    listGroup (a.project M.action).generators ≤ listGroup (b.project M.action).generators ↔
      listGroup a.generators ≤ listGroup b.generators := by
  simp only [GeneratorCoset.project,listGroup_map]
  constructor
  · intro h g hg
    exact (Subgroup.mem_map_iff_mem M.injective).mp (h (Subgroup.mem_map_of_mem M.action hg))
  exact Subgroup.map_mono

def stable (p q : A.Packet B u) :=
  bit (listGroup (p.value.project (A.covers B).action).generators ≤
      listGroup (q.value.project (A.covers B).action).generators)

theorem stable_le (p q : A.Packet B u) : stable p q ≤ 1 := by
  unfold stable bit
  split <;> decide

variable [Finite Q] (p : A.Packet B u)

theorem stable_iff (q : A.Packet B u) (h : q.value.solutions ⊆ p.value.solutions) :
    stable p q < 1 ↔ q.height < p.height := by
  rw [stable,read_le]
  have hs := groups_le h
  by_cases eq : listGroup p.value.generators ≤ listGroup q.value.generators
  · rw [bit_true eq]
    have he := le_antisymm eq hs
    rw [Side.Packet.height,Side.Packet.height,A.rank_eq,A.rank_eq,he]
    simp
  rw [bit_false eq]
  exact iff_of_true (by decide) (by
    by_contra hn
    exact eq (groups_le (A.rank_reverse B h hn)))

theorem strict_candidate (a : GeneratorCoset (A.Product B))
    (ha : a.solutions ⊆ p.value.solutions) (he : a.solutions ⊆ A.equality B u) :
    stable p (A.packet B u a he) < 1 ↔ (A.packet B u a he).height < p.height := by
  refine stable_iff p _ ?_
  change (A.compressed B u a he).solutions ⊆ _
  rw [A.compressed_eq]
  exact (A.envelope_mono B u ha).trans p.full

end GI.RAM.QuarticJoined
