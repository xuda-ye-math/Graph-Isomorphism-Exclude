module

public import GIMachine.First.Affine.Data

@[expose] public section

/-!
# The bounded radical walk

After the common centralizer reaches the base, the walk leaves its
state unchanged. Each earlier pass either restarts with no columns or
prepends one column. From the initial state, the number of columns is
therefore bounded by the number of passes already performed.
-/

namespace GI.RAM.First.Affine.RadicalRun

open GI.Tables.Fixed

variable {d k a : ℕ} {x : ImageTask d k} (D : Joint.Locator d a 0)

def next (s : Radical.State x a) : Radical.State x a :=
  letI := s.current.leTest s.base
  if h : s.current.group ≤ s.base.group then s
  else (s.advance D (lt_of_le_not_ge s.above h)).1.val

theorem stopped (s : Radical.State x a) (h : s.current.group ≤ s.base.group) :
    next D s = s := by
  rw [next, dite_eq_left h]

theorem advancing (s : Radical.State x a) (h : s.base.group < s.current.group) :
    next D s = (s.advance D h).1.val := by
  rw [next, dite_eq_right h.not_ge]

theorem finish_eq (s : Radical.State x a) (n : ℕ) (h : s.weight < n) :
    (Radical.State.finish D n s h).1.toState = (next D)^[n] s := by
  induction n generalizing s with
  | zero => exact False.elim (Nat.not_lt_zero _ h)
  | succ n ih =>
    rw [Radical.State.finish]
    split
    · rename_i he
      exact (Function.iterate_fixed (stopped D s he) _).symm
    · rename_i he
      have ht := lt_of_le_not_ge s.above he
      rw [Function.iterate_succ_apply, advancing D s ht]
      exact ih _ _

def growth (s : Radical.State x a) (h : s.base.group < s.current.group) :=
  s.base.grow (s.base.findAtom s.current h).elem

def perfect (s : Radical.State x a) (h : s.base.group < s.current.group) : Prop :=
  Group.IsPerfect (ChiefStep.sectionGroup s.base.group (growth s h).group)

theorem step (s : Radical.State x a) (h : s.base.group < s.current.group)
    (hp : perfect s h) : Radical.Step s.base (growth s h) :=
  ⟨s.base.chief_grow _ (s.base.findAtom s.current h) hp,hp⟩

theorem next_count (s : Radical.State x a) :
    (next D s).columns.length ≤ s.columns.length + 1 := by
  by_cases h : s.current.group ≤ s.base.group
  · rw [stopped D s h]
    exact Nat.le_succ _
  · rw [advancing D s (lt_of_le_not_ge s.above h)]
    dsimp only [Radical.State.advance]
    by_cases hp : perfect s (lt_of_le_not_ge s.above h)
    · unfold perfect growth at hp
      rw [dite_eq_left hp]
      exact le_rfl
    · unfold perfect growth at hp
      rw [dite_eq_right hp]
      exact Nat.zero_le _

def walk (x : ImageTask d k) (i : ℕ) := (next D)^[i] (Radical.State.initial x a)

theorem walk_succ (x : ImageTask d k) (i : ℕ) :
    walk D x (i + 1) = next D (walk D x i) :=
  Function.iterate_succ_apply' ..

theorem count (x : ImageTask d k) (i : ℕ) : (walk D x i).columns.length ≤ i := by
  induction i with
  | zero => exact le_rfl
  | succ i ih =>
    rw [walk_succ]
    exact (next_count D _).trans (Nat.succ_le_succ ih)

def rounds (n : ℕ) := (n ^ 2 + 1) ^ 2

theorem computed (x : ImageTask d k) :
    (Radical.compute D x).1.toState = walk D x (rounds x.b) :=
  finish_eq D _ _ _

end GI.RAM.First.Affine.RadicalRun
