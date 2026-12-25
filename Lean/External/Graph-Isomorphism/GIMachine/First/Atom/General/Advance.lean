module

public import GIMachine.First.Atom.General.Orbit

@[expose] public section

/-!
# Preserving a chosen lift through a degree reduction

When the search recurses, the exposed domain and its ordered
generators stay the same under promotion. Only the inclusion of a
subgroup is added to the lift. This transfers a semantic witness to
the child without adding anything to its visible request.
-/

noncomputable section

namespace GI.RAM.First.Atom.General

open GI.Service

namespace Query

variable (q : Query)

private theorem expose_at (k : ℕ) (he : q.fuel = k) :
    q.exposed = q.v.D.exposeAux q.s q.hs q.φ q.proper q.subnormal q.t q.ht k
      (he ▸ q.enough) := by
  subst k
  rfl

private theorem predecessor : q.fuel = q.fuel - 1 + 1 :=
  (Nat.sub_add_cancel (Nat.succ_le_of_lt ((Nat.zero_le _).trans_lt q.enough))).symm

def model (h : q.outside = none) : GI.Service.Exposure q.φ (Fintype.card q.v.X) :=
  q.partition.exposure q.s q.hs q.φ q.proper q.subnormal (q.exact_kernel h)

theorem finish (h : q.outside = none) : q.exposed = q.model h := by
  rw [q.expose_at _ q.predecessor,Domain.exposeAux]
  split
  · rfl
  rename_i g he
  exact (Option.some_ne_none g (he.symm.trans h)).elim

theorem descend (h : ¬q.outside = none) :
    q.exposed = GI.Service.Exposure.promote
      (φ := q.φ) (A := q.subgroup) (q.child h).exposed q.drop.le := by
  rw [q.expose_at _ q.predecessor,Domain.exposeAux]
  split
  · rename_i he
    exact (h he).elim
  rfl

end Query

namespace Task

variable {C : Selector} (x : Task C)

theorem exists_child (h : ¬x.q.outside = none) :
    ∃ z : x.q.subgroup, C.valid (x.q.child h).exposed x.d z ∧ z.val = x.z := by
  have ok := x.ok
  rw [x.q.descend h] at ok
  obtain ⟨y,hy,hz⟩ := ok
  exact ⟨(x.q.child h).exposed.lift y,⟨y,hy,rfl⟩,hz⟩

def child (h : ¬x.q.outside = none) : Task C where
  q := x.q.child h
  d := x.d
  z := (x.exists_child h).choose
  ok := (x.exists_child h).choose_spec.1

theorem included (h : ¬x.q.outside = none) :
    x.q.subgroup.subtype (x.child h).z = x.z :=
  (x.exists_child h).choose_spec.2

def next : Option (Task C) :=
  if h : x.q.outside = none then none else some (x.child h)

theorem next_size (y : Task C) (he : x.next = some y) :
    y.q.v.n < x.q.v.n ∧ y.q.s.length ≤ x.q.v.n ^ 2 ∧
    y.q.t.length ≤ x.q.v.n ^ 2 ∧ y.d = x.d := by
  unfold next at he
  split at he
  · contradiction
  rename_i h
  cases he
  exact ⟨(x.q.child_size h).1,(x.q.child_size h).2.1,(x.q.child_size h).2.2,rfl⟩

end Task

end GI.RAM.First.Atom.General
