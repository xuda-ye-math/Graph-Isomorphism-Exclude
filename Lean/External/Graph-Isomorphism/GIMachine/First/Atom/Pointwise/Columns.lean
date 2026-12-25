module

public import GIMachine.First.Atom.Probe.Tables
public import GIMachine.First.Atom.Pointwise.Joined

@[expose] public section

/-!
# Joining and projecting numbered permutation columns

Each entry in the joined list consists of the two actions of one group
element. In particular, equal images on the smaller domain do not
collapse two different generators on the faithful domain.
-/

namespace GI.RAM.First.Atom.Pointwise

open Formula Image
open GI.Faithful (Perm)

variable {α : Type} {Γ : Context α} {n m : α → ℕ}
    {p : ∀ a, Perm (n a)} {q : ∀ a, Perm (m a)} {w : ∀ a, Perm (n a + m a)}

theorem join_table (hn : Num Γ n) (hm : Num Γ m)
    (hp : Scan.Table Γ p) (hq : Scan.Table Γ q)
    (hl : ∀ a i, w a (Fin.castAdd (m a) i) = Fin.castAdd (m a) (p a i))
    (hr : ∀ a j, w a (Fin.natAdd (n a) j) = Fin.natAdd (n a) (q a j)) :
    Scan.Table Γ w := by
  let k := fun a => n a + m a
  have hi := Num.finIndex Γ k
  have hd := hn.liftFin k
  have left := (hp.liftFin k).read hi
  have right := hd.add ((hq.liftFin k).read (hi.sub hd))
  apply Scan.table (hn.add hm)
  apply (hi.iteLt hd left right).congr
  rintro ⟨a,i⟩
  obtain ⟨j,rfl⟩ := (finSumFinEquiv (m := n a) (n := m a)).surjective i
  cases j with
  | inl j =>
    simp only [finSumFinEquiv_apply_left, Fin.val_castAdd, hl,
      ite_eq_left j.isLt, Scan.value_eq]
  | inr j =>
    simp only [finSumFinEquiv_apply_right, Fin.val_natAdd, hr,
      ite_eq_right (Nat.not_lt.mpr (Nat.le_add_right (n a) j.val)),
      Nat.add_sub_cancel_left, Scan.value_eq]

theorem left_table (hn : Num Γ n) (hw : Scan.Table Γ w)
    (hl : ∀ a i, w a (Fin.castAdd (m a) i) = Fin.castAdd (m a) (p a i)) :
    Scan.Table Γ p := by
  apply Scan.table hn
  apply ((hw.liftFin n).apply (j := fun z => Fin.castAdd (m z.1) z.2)
    (Num.finIndex Γ n)).congr
  intro z
  rw [hl, Fin.val_castAdd]

variable {B : α → Type} (s : ∀ a, List (B a))
    (u : ∀ a, B a → Perm (n a)) (z : ∀ a, B a → Perm (n a + m a))

theorem join_list (t : ∀ a, B a → Perm (m a))
    (hn : Num Γ n) (hm : Num Γ m)
    (hu : PermList Γ (fun a => (s a).map (u a)))
    (ht : PermList Γ (fun a => (s a).map (t a)))
    (hl : ∀ a g i, z a g (Fin.castAdd (m a) i) = Fin.castAdd (m a) (u a g i))
    (hr : ∀ a g j, z a g (Fin.natAdd (n a) j) = Fin.natAdd (n a) (t a g j)) :
    PermList Γ (fun a => (s a).map (z a)) := by
  let k := fun a => (s a).length
  apply Probe.mapTables (l := s) z (Probe.count (l := s) (f := u) hu)
  exact join_table (hn.liftFin k) (hm.liftFin k) (Probe.entries (l := s) (f := u) hu hn)
    (Probe.entries (l := s) (f := t) ht hm) (fun b => hl b.1 ((s b.1).get b.2))
    (fun b => hr b.1 ((s b.1).get b.2))

theorem left_list (hn : Num Γ n) (hm : Num Γ m)
    (hz : PermList Γ (fun a => (s a).map (z a)))
    (hl : ∀ a g i, z a g (Fin.castAdd (m a) i) = Fin.castAdd (m a) (u a g i)) :
    PermList Γ (fun a => (s a).map (u a)) := by
  let k := fun a => (s a).length
  apply Probe.mapTables (l := s) u (Probe.count (l := s) (f := z) hz)
  exact left_table (m := fun b : Σ a, Fin (k a) => m b.1)
    (hn.liftFin k) (Probe.entries (l := s) (f := z) hz (hn.add hm))
    (fun b => hl b.1 ((s b.1).get b.2))

end GI.RAM.First.Atom.Pointwise
