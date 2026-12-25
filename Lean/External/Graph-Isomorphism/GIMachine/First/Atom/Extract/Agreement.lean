module

public import GIMachine.First.Atom.Extract.Task

@[expose] public section

/-!
# Agreement with the abstract faithful atom

The comparison is on serialized permutations, so the inclusions of
successive subgroups have no effect on the comparison. Once a terminal
node has been reached all remaining rounds leave its generators alone.
-/

namespace GI.RAM.First.Atom.Extract.Task

open GI.Service

theorem agrees (t : Task) (k : ℕ) (hk : Nat.card t.v.G ≤ 2^k) :
    (t.walk k).answer = t.target k hk := by
  induction k generalizing t with
  | zero =>
    have := t.finite
    exact ((Finite.one_lt_card (α := t.v.G)).not_ge hk).elim
  | succ k ih =>
    rw [target,Domain.extract]
    split
    · rename_i ha
      change t.part.abelian = true at ha
      have h : t.done := by rw [done,ha]; rfl
      rw [walk_done _ h,answer,ite_eq_left ha]
      rfl
    · rename_i ha
      change ¬t.part.abelian = true at ha
      split
      · rename_i he
        change t.outside = none at he
        have h : t.done := by simp [done,he]
        rw [walk_done _ h,answer,ite_eq_right ha]
        rfl
      · rename_i g he
        change t.outside = some g at he
        have h : ¬t.done := by simp [done,ha,he]
        rw [walk_descend _ h]
        exact ih t.child (t.descend hk he)

theorem faithful (t : Task) : (t.walk (t.v.n ^ 2)).answer =
    t.serialize (t.v.D.faithfulAtom t.gens t.generates).val := by
  have hk : Nat.card t.v.G ≤ 2^(Fintype.card t.v.X ^ 2) := by
    rw [pow_two,← Nat.card_eq_fintype_card]
    exact card_le_degree_pow _ t.v.D.faithful
  rw [← t.v.size]
  exact agrees t _ hk

end GI.RAM.First.Atom.Extract.Task
