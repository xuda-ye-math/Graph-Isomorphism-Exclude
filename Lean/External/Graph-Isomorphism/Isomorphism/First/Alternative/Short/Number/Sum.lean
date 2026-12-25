module

public import GIMachine.First.Lift.Action
public import GIMachine.First.Scan.Permutations
public import Isomorphism.First.Alternative.Short.Compress.Raw

@[expose] public section

/-!
# Joining the two faithful projections

The source permutation places the numbered top first and the numbered
local action second, with all block points retained in each summand.
No inverse of an abstract group is evaluated by the machine.
-/

namespace GI.RAM.ShortRead

open Formula First GI.Faithful

theorem block_value {m n : ℕ} (p : Perm m) (q : Perm n) (i : Fin (m+n)) :
    (if i.val < m then Scan.value p i.val else m+Scan.value q (i.val-m)) =
      (Lift.block m n (p,q) i).val := by
  obtain ⟨z,rfl⟩ := (finSumFinEquiv (m := m) (n := n)).surjective i
  cases z with
  | inl j =>
    change (if j.val < m then Scan.value p j.val else _) =
      (Lift.block m n (p,q) (Fin.castAdd n j)).val
    rw [ite_eq_left j.isLt,Scan.value_eq,Lift.left]
    rfl
  | inr j =>
    change (if m+j.val < m then _ else m+Scan.value q (m+j.val-m)) =
      (Lift.block m n (p,q) (Fin.natAdd m j)).val
    rw [ite_eq_right (by omega),Nat.add_sub_cancel_left,Scan.value_eq,Lift.right]
    rfl

theorem block_table {α : Type} {Γ : Context α} {m n : α → ℕ}
    {p : ∀ a, Perm (m a)} {q : ∀ a, Perm (n a)}
    (hm : Num Γ m) (hn : Num Γ n) (hp : Scan.Table Γ p) (hq : Scan.Table Γ q) :
    Scan.Table Γ (fun a => Lift.block (m a) (n a) (p a,q a)) := by
  let k := fun a => m a + n a
  have i := Num.finIndex Γ k
  have u := hm.liftFin k
  have v := i.iteLt u ((hp.liftFin k).read i)
    (u.add ((hq.liftFin k).read (i.sub u)))
  exact Scan.table (hm.add hn) (v.congr fun z => block_value _ _ z.2)

theorem source_table {α : Type} {Γ : Context α} {d : α → ℕ}
    {r : ∀ a, Short (d a)} {z : ∀ a, (r a).Source}
    (ht : Num Γ (fun a => (r a).topDegree)) (hl : Num Γ (fun a => (r a).localDegree))
    (hp : Scan.Table Γ (fun a => (r a).onTop ((r a).first (z a))))
    (hq : Scan.Table Γ (fun a => (r a).onLocal ((r a).second (z a)))) :
    Scan.Table Γ (fun a => (r a).onSource (z a)) :=
  block_table ht hl hp hq

end GI.RAM.ShortRead
