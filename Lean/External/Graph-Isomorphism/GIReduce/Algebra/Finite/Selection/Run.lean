module

public import GIReduce.Algebra.Finite.Selection.Step

@[expose] public section

/-!
# Executable solvable linear decomposition

Each nonterminal step either doubles the layer order with the scalar
group unchanged, or doubles the scalar group and resets the layer.
The two logarithmic counters use at most the square of the faithful
permutation degree each. They are used only in proofs. The program
initializes both lists with the terminal derived subgroup of the
permutation cover and uses the explicit fuel bound.
-/

namespace GI.FiniteAlgebra.Dispatch

universe u v w

variable {p : ℕ} [Fact p.Prime] {P : Type w} [Fintype P]

namespace Frame

variable {N : Frame.{u,v} p P}

namespace Stage

noncomputable def reserve (N : Frame.{u,v} p P) (A : Subgroup N.G) : ℕ :=
  Fintype.card P ^ 2 - Nat.log 2 (Nat.card A)

theorem reserve_le (A : Subgroup N.G) : reserve N A ≤ Fintype.card P ^ 2 := Nat.sub_le _ _

theorem reserve_drop {A B : Subgroup N.G} (h : A < B) : reserve N B < reserve N A := by
  have hh := Nat.log_mono_right (b := 2) (subgroup_doubles h)
  rw [mul_comm,Nat.log_mul_base (by decide) Nat.card_pos.ne'] at hh
  have hi := Nat.log_mono_right (b := 2)
    (B.card_le_card_group.trans (card_le_degree_pow N.π N.faithful))
  rw [Nat.log_pow (by decide),Nat.card_eq_fintype_card (α := P),← pow_two] at hi
  unfold reserve
  omega

noncomputable def rank (X : N.Stage) :=
  reserve N X.A * (Fintype.card P ^ 2 + 1) + reserve N X.E

theorem rank_bound (X : N.Stage) : X.rank < (Fintype.card P ^ 2 + 1)^2 := by
  rw [rank,pow_two (Fintype.card P ^ 2 + 1),Nat.succ_mul]
  exact Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_right _ (reserve_le X.A))
    (Nat.lt_succ_of_le (reserve_le X.E))

theorem grow_lt {X Y : N.Stage} (h : X.A = Y.A) (ht : X.E < Y.E) : Y.rank < X.rank := by
  rw [rank,rank,h]
  exact Nat.add_lt_add_left (reserve_drop ht) _

theorem restart_lt {X Y : N.Stage} (h : X.A < Y.A) : Y.rank < X.rank := by
  apply lt_of_lt_of_le _ (Nat.le_add_right _ _)
  have ht := Nat.mul_le_mul_right (Fintype.card P ^ 2 + 1)
    (show reserve N Y.A + 1 ≤ reserve N X.A from reserve_drop h)
  rw [Nat.succ_mul] at ht
  exact (Nat.add_lt_add_left (Nat.lt_succ_of_le (reserve_le Y.E)) _).trans_le ht

structure Output (N : Frame.{u,v} p P) (k : ℕ) where
  decision : N.Decision
  visits : ℕ
  bound : visits ≤ k

def Output.more {k : ℕ} (x : Output N k) : Output N (k+1) :=
  ⟨x.decision,x.visits+1,Nat.succ_le_succ x.bound⟩

variable [DecidableEq P]

def run (hn : 0 < N.dimension) :
    ∀ (k : ℕ) (X : N.Stage), X.rank < k → Output N k
  | 0, _, h => False.elim (Nat.not_lt_zero _ h)
  | k+1, X, h =>
    match X.step hn with
    | .done d => ⟨d,1,Nat.succ_le_succ (Nat.zero_le _)⟩
    | .grow Y he ht => (run hn k Y (Nat.lt_of_lt_of_le (grow_lt he ht) (Nat.le_of_lt_succ h))).more
    | .restart Y ht => (run hn k Y (Nat.lt_of_lt_of_le (restart_lt ht) (Nat.le_of_lt_succ h))).more

end Stage

variable [DecidableEq P] (N : Frame.{u,v} p P) (hn : 0 < N.dimension)

def search : Stage.Output N ((Fintype.card P ^ 2 + 1)^2) :=
  Stage.run hn _ (Stage.initial N hn) (Stage.rank_bound _)

theorem search_visits : (N.search hn).visits ≤ (Fintype.card P ^ 2 + 1)^2 :=
  (N.search hn).bound

end Frame

def effective (p : ℕ) [Fact p.Prime] (P : Type w) [Fintype P] [DecidableEq P] :
    Selector.{u,v} p P where
  choose N hn := (N.search hn).decision
  abelian N hn ha := N.abelianChoice hn ha

end GI.FiniteAlgebra.Dispatch
