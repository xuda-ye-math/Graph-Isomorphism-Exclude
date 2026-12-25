module

public import GIMachine.First.Atom.View

@[expose] public section

/-!
# A descending chain of faithful domains

Each node carries its current nontrivial group and its generators.
The faithful point ordering stays unchanged. At an abelian piece or
a piece equal to the whole group the chain stays at its current node.
-/

noncomputable section

namespace GI.RAM.First.Atom.Extract

open GI.Service

structure Task where
  v : View
  [nontrivial : Nontrivial v.G]
  gens : List v.G
  generates : listGroup gens = ⊤

attribute [instance] Task.nontrivial

namespace Task

variable (t : Task)

def part := t.v.D.piece t.gens t.generates

def child : Task where
  v := t.v.restrict t.part.sub
  nontrivial := t.part.sub.nontrivial_iff_ne_bot.mpr t.part.ne
  gens := fullList t.part.sub t.part.gens t.part.generated
  generates := fullList_eq _ _ _

def outside := t.v.D.outside t.gens t.part.gens

def done := t.part.abelian || t.outside.isNone

def next := if t.done then t else t.child

def walk (k : ℕ) := Task.next^[k] t

def chosen := nonidentity t.gens (t.generates ▸ top_ne_bot)

def primary := t.v.D.primeOrder t.chosen.val t.chosen.property

def serialize (g : t.v.G) := (Codec.permutation t.v.n).put (t.v.act g)

def word := (Codec.permutation t.v.n).list.put (t.gens.map t.v.act)

def answer :=
  if t.part.abelian then t.child.serialize t.child.primary.val else t.serialize t.chosen.val

def target (k : ℕ) (hk : Nat.card t.v.G ≤ 2^k) :=
  t.serialize (t.v.D.extract t.gens t.generates k hk).val

theorem child_map : t.child.gens.map t.child.v.act = t.part.gens.map t.v.act := by
  change (fullList t.part.sub t.part.gens t.part.generated).map
    (t.v.act ∘ t.part.sub.subtype) = _
  rw [← List.map_map,fullList,liftList_map]

theorem child_word : t.child.word =
    (Codec.permutation t.v.n).list.put (t.part.gens.map t.v.act) := by
  rw [word,child_map]
  rfl

theorem walk_done (h : t.done) (k : ℕ) : t.walk k = t :=
  Function.iterate_fixed (show next t = t from ite_eq_left h) _

theorem walk_succ (k : ℕ) : t.walk (k+1) = (t.walk k).next :=
  Function.iterate_succ_apply' ..

theorem walk_descend (h : ¬ t.done) (k : ℕ) : t.walk (k+1) = t.child.walk k := by
  rw [walk,Function.iterate_succ_apply,next,ite_eq_right h]
  rfl

theorem degree (k : ℕ) : (t.walk k).v.n = t.v.n := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [walk_succ,next]
    split <;> exact ih

theorem finite : Finite t.v.G := Finite.of_injective _ t.v.faithful

theorem descend {k : ℕ} (hk : Nat.card t.v.G ≤ 2^(k+1))
    {g : t.v.G} (h : t.outside = some g) : Nat.card t.child.v.G ≤ 2^k := by
  have := t.finite
  have hlt : t.part.sub < ⊤ := lt_top_iff_ne_top.mpr (by
    intro eq
    have hn := (t.v.D.outside_some t.gens t.part.gens h).2
    rw [t.part.generated,eq] at hn
    exact hn (Subgroup.mem_top g))
  have hd := subgroup_doubles hlt
  rw [Subgroup.card_top] at hd
  rw [pow_succ'] at hk
  exact Nat.le_of_mul_le_mul_left (hd.trans hk) (by decide)

end Task

end GI.RAM.First.Atom.Extract
