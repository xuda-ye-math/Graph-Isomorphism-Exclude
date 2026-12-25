module

public import GIMachine.First.Atom.Number
public import GIMachine.First.Image.Conditional

@[expose] public section

/-!
# Requests and responses of the normal-piece search

There is a single child on a smaller ordered point set. The child
receives a degree and an ordered permutation list. Its response uses
its own degree. The parent keeps the original generators for lifting.
-/

noncomputable section

namespace GI.RAM.First.Atom.Route

open Formula GI.Service
open GI.Faithful (Perm)

structure Job where
  v : View
  [nt : Nontrivial v.G]
  s : List v.G
  hs : listGroup s = ⊤

attribute [instance] Job.nt

def child {G X : Type} [Group G] [DecidableEq G] [Fintype X] [DecidableEq X]
    [Nontrivial G] (D : Domain G X) (s : List G) (hs : listGroup s = ⊤) : Job :=
  @Job.mk (View.ofDomain D) ‹Nontrivial G› s hs

def packed {n : ℕ} (l : List (Perm n)) : Bits := (Codec.permutation n).list.put l

def request : Option Job → Bits
  | none => []
  | some j => Codec.nat.put j.v.n ++ packed (j.s.map j.v.act)

def response : Option Job → Bits
  | none => []
  | some j => packed ((j.v.D.piece j.s j.hs).gens.map j.v.act)

def rank : Option Job → ℕ
  | none => 0
  | some j => j.v.n + 1

def width (j : Job) := max j.s.length (j.v.n ^ 2)

def capacity : Option Job → ℕ
  | none => 0
  | some j => j.v.n + 1 + (width j + 1 + width j * ((j.v.n + 1) * (j.v.n + 1)))

structure Port (n m : ℕ) where
  target : Option Job
  smaller : ∀ j, target = some j → j.v.n < n
  short : ∀ j, target = some j → j.s.length ≤ max m (n ^ 2)

namespace Port

variable {n m k : ℕ}

def stop : Port n m := ⟨none,by simp,by simp⟩

def call (j : Job) (hn : j.v.n < n) (hm : j.s.length ≤ max m (n ^ 2)) : Port n m :=
  ⟨some j,by intro x h; cases h; exact hn,by intro x h; cases h; exact hm⟩

def widen (p : Port n k) (hk : k ≤ n ^ 2) : Port n m :=
  ⟨p.target,p.smaller,fun j he =>
    (p.short j he).trans ((max_le hk le_rfl).trans (le_max_right _ _))⟩

theorem capacity_le (j : Job) (p : Port j.v.n j.s.length) :
    capacity p.target ≤ capacity (some j) := by
  cases he : p.target with
  | none => exact Nat.zero_le _
  | some u =>
    have hn := (p.smaller u he).le
    have hw : width u ≤ width j := max_le (p.short u he)
      ((Nat.pow_le_pow_left hn 2).trans (le_max_right _ _))
    have hm := Nat.add_le_add_right hn 1
    exact Nat.add_le_add hm (Nat.add_le_add (Nat.add_le_add_right hw 1)
      (Nat.mul_le_mul hw (Nat.mul_le_mul hm hm)))

end Port

theorem packed_bound {n m : ℕ} (l : List (Perm n)) (h : l.length ≤ m) :
    (packed l).length ≤ m + 1 + m * ((n + 1) * (n + 1)) := by
  apply ((Codec.permutation n).list_length_le l ((n+1)*(n+1)) (fun g _ => ?_)).trans
  · exact Nat.add_le_add (Nat.add_le_add_right h _) (Nat.mul_le_mul_right _ h)
  · rw [← pow_two]
    exact Tables.Size.permutation le_rfl g

theorem request_le (x : Option Job) : (request x).length ≤ capacity x := by
  cases x with
  | none => exact le_rfl
  | some j =>
    rw [request, List.length_append, Codec.nat_length]
    apply Nat.add_le_add_left
    exact packed_bound _ (by rw [List.length_map]; exact le_max_left _ _)

theorem response_le (x : Option Job) : (response x).length ≤ capacity x := by
  cases x with
  | none => exact le_rfl
  | some j =>
    apply le_trans _ (Nat.le_add_left _ (j.v.n+1))
    apply packed_bound
    rw [List.length_map]
    have h := (j.v.D.piece j.s j.hs).length
    exact h.trans ((Nat.pow_le_pow_left j.v.size.le 2).trans (le_max_right _ _))

end GI.RAM.First.Atom.Route
