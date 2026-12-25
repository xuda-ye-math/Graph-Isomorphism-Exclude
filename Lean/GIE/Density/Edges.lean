module

public import GIE.Packing.Clique
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-! # Oriented edge counts on finite vertex sets -/

noncomputable section
namespace GIE.Density

open Finset GIE.Flow GIE.Packing
open scoped Classical
variable {V : Type} {G : SimpleGraph V}
variable {A B C S T W U X Y Z : Finset V} {x y z : V} {h k m n d : ℕ}

def nbr (G : SimpleGraph V) (A : Finset V) (x : V) := A.filter (G.Adj x)
abbrev deg (G : SimpleGraph V) (A : Finset V) (x : V) := (nbr G A x).card
abbrev size (G : SimpleGraph V) (A : Finset V) := mass G.Adj A A

@[simp] theorem mem_nbr : y ∈ nbr G A x ↔ y ∈ A ∧ G.Adj x y := mem_filter

theorem nbr_sub : nbr G A x ⊆ A := filter_subset _ _

theorem reverse (G : SimpleGraph V) (A B : Finset V) :
    mass G.Adj A B = mass G.Adj B A := by
  have e : flip G.Adj = G.Adj :=
    funext fun _ => funext fun _ => propext ⟨fun e => SimpleGraph.Adj.symm e,
      fun e => SimpleGraph.Adj.symm e⟩
  exact (reverse_mass G.Adj A B).trans (by rw [e])

theorem lower (s : ∀ x ∈ A, d ≤ deg G B x) : d*A.card ≤ mass G.Adj A B := by
  have r : (∑ _ ∈ A, d) ≤ mass G.Adj A B := sum_le_sum s
  rw [sum_const] at r
  rw [Nat.mul_comm]
  exact r

theorem upper (s : ∀ x ∈ A, deg G B x ≤ d) : mass G.Adj A B ≤ d*A.card := by
  have r : mass G.Adj A B ≤ (∑ _ ∈ A, d) := sum_le_sum s
  rw [sum_const] at r
  rw [Nat.mul_comm]
  exact r

theorem mass_le (l : A ⊆ S) (r : B ⊆ T) : mass G.Adj A B ≤ mass G.Adj S T :=
  mass_into l (fun _ _ _ h _ => r h)

theorem deg_lt (a : x ∈ A) : deg G A x < A.card := by
  refine card_lt_card ((ssubset_iff_of_subset nbr_sub).mpr ⟨x,a,?_⟩)
  exact fun e => (mem_nbr.mp e).2.ne rfl

theorem size_lt (G : SimpleGraph V) (a : A.Nonempty) : size G A < A.card * A.card :=
  (upper (d := A.card-1) (fun x e => Nat.le_sub_one_of_lt (deg_lt e))).trans_lt
    (Nat.mul_lt_mul_of_pos_right (Nat.sub_lt (card_pos.mpr a) (by decide)) (card_pos.mpr a))

variable [DecidableEq V]

theorem add_first (G : SimpleGraph V) (d : Disjoint A B) (C : Finset V) :
    mass G.Adj (A ∪ B) C = mass G.Adj A C + mass G.Adj B C := sum_union d

theorem add_last (G : SimpleGraph V) (d : Disjoint A B) (C : Finset V) :
    mass G.Adj C (A ∪ B) = mass G.Adj C A + mass G.Adj C B := by
  rw [reverse,add_first _ d,reverse _ A,reverse _ B]

theorem sizes (G : SimpleGraph V) (d : Disjoint A B) :
    size G (A ∪ B) = size G A + size G B + 2 * mass G.Adj A B := by
  unfold size
  rw [add_first _ d,add_last _ d,add_last _ d,reverse _ B A]
  omega

end GIE.Density
