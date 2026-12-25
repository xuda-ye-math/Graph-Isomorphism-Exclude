module

public import GIReduce.Table.Fixed.Estimates.Radical.Centralizer

@[expose] public section

/-!
# Invariants for growing the solvable radical and the socle

The base is always solvable. The current node is the common
centralizer of the columns modulo the base. Each added column lies
in the previous common centralizer, so distinct columns commute.
When the base grows, all columns may be discarded and recomputed.
-/

namespace GI.Tables.Fixed.Radical

variable {d k a : ℕ} {x : ImageTask d k}

structure State (x : ImageTask d k) (a : ℕ) where
  base : Node x
  solvable : Group.IsSolvable base.group
  current : Node x
  columns : List (Column base a)
  commute : columns.Pairwise (fun c e => c.upper.group ≤ e.center)
  exact : ∀ g, g ∈ current.group ↔ ∀ c ∈ columns, g ∈ c.center

attribute [instance] State.solvable

namespace State

def reset (B : Node x) [Group.IsSolvable B.group] (a : ℕ) : State x a where
  base := B
  solvable := inferInstance
  current := Node.top x
  columns := []
  commute := .nil
  exact := by simp [Node.top]

def initial (x : ImageTask d k) (a : ℕ) : State x a :=
  letI : Group.IsSolvable (Node.bot x).group := inferInstanceAs (Group.IsSolvable (⊥ : Subgroup x.P))
  reset (Node.bot x) a

variable (s : State x a)

theorem above : s.base.group ≤ s.current.group :=
  fun g hg => (s.exact g).mpr fun c _ => c.contains hg

def add (c : Column s.base a) (h : c.upper.group ≤ s.current.group) : State x a where
  base := s.base
  solvable := s.solvable
  current := c.centralize s.current
  columns := c :: s.columns
  commute := List.pairwise_cons.mpr ⟨fun _ he g hg => (s.exact g).mp (h hg) _ he,s.commute⟩
  exact := by
    intro g
    change g ∈ s.current.group ⊓ c.center ↔ _
    rw [Subgroup.mem_inf,s.exact,List.forall_mem_cons,and_comm]

noncomputable def weight := (x.b ^ 2 + 1) * (x.b ^ 2 - s.base.rank) + s.current.rank

theorem length : s.weight < (x.b ^ 2 + 1) ^ 2 := by
  have hp := Nat.mul_le_mul_left (x.b ^ 2 + 1) (Nat.sub_le (x.b ^ 2) s.base.rank)
  have hk := s.current.rank_bound
  rw [weight,pow_two (x.b ^ 2 + 1),Nat.mul_add,Nat.mul_one]
  omega

theorem add_lt (c : Column s.base a) (h : c.upper.group ≤ s.current.group) :
    (s.add c h).weight < s.weight :=
  Nat.add_lt_add_left ((c.centralize s.current).rank_mono s.current (c.centralize_lt _ h)) _

theorem reset_lt (B : Node x) [Group.IsSolvable B.group] (h : s.base.group < B.group) :
    (reset B a).weight < s.weight := by
  have hr := s.base.rank_mono B h
  have hb := B.rank_bound
  have hh := (Node.top x).rank_bound
  have hd := Nat.mul_le_mul_left (x.b ^ 2 + 1)
    (show x.b ^ 2 - B.rank + 1 ≤ x.b ^ 2 - s.base.rank by omega)
  rw [Nat.mul_add,Nat.mul_one] at hd
  simp only [weight,reset]
  omega

end State

end GI.Tables.Fixed.Radical
