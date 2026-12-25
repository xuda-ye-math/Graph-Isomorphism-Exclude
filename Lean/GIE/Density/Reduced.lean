module

public import GIE.Density.Cost

@[expose] public section

/-! # A minimum-order bag graph above an affine density threshold -/

noncomputable section
namespace GIE.Density

open Finset GIE.Flow GIE.Packing
open scoped Classical
variable {V : Type} {G : SimpleGraph V}
variable {A B C S T W U X Y Z : Finset V} {x y z : V} {h k : ℕ}
variable [DecidableEq V]
variable {M N L : Finset (Finset V)}

variable {r d f z : ℕ}

structure Reduced (G : SimpleGraph V) (U : Finset V) (r d f z : ℕ)
    (M : Finset (Finset V)) : Prop extends Bags G U M where
  large : r ≤ M.card
  balance : size (quotient G) M + f = d*M.card + z
  minimal : ∀ L, Bags G U L → r ≤ L.card → d*L.card ≤ size (quotient G) L + f →
    M.card ≤ L.card

omit [DecidableEq V] in
theorem reduce (s : Bags G U L) (a : r ≤ L.card) (b : d*L.card ≤ size (quotient G) L + f) :
    ∃ M z, Reduced G U r d f z M ∧ M.card ≤ L.card := by
  let P (n : ℕ) := ∃ M, Bags G U M ∧ r ≤ M.card ∧ d*M.card ≤ size (quotient G) M + f ∧ M.card = n
  have e : ∃ n, P n := ⟨_,L,s,a,b,rfl⟩
  obtain ⟨M,h,u,v,c⟩ := Nat.find_spec e
  obtain ⟨z,w⟩ := Nat.exists_eq_add_of_le v
  refine ⟨M,z,⟨h,u,w,?_⟩,c.le.trans (Nat.find_min' e ⟨L,s,a,b,rfl⟩)⟩
  exact fun N x y l => c.le.trans (Nat.find_min' e ⟨N,x,y,l,rfl⟩)

theorem Reduced.twice (w : Reduced G U r d f z M) (p : r < M.card)
    (a : A ∈ M) (v : B ∈ nbr (quotient G) M A) :
    d+z < 2+2*deg (quotient G) (nbr (quotient G) M A) B := by
  obtain ⟨l,h⟩ := mem_nbr.mp v
  obtain ⟨N,b,c,e⟩ := merge_cost w.toBags a l h
  have q : size (quotient G) N + f < d*N.card :=
    lt_of_not_ge fun t => (w.minimal N b (by omega) t).not_gt (by omega)
  have x := w.balance
  rw [← c,Nat.mul_add,Nat.mul_one] at x
  omega

omit [DecidableEq V] in
theorem minimum (G : SimpleGraph V) (h : A.Nonempty) :
    ∃ x ∈ A, deg G A x * A.card ≤ size G A := by
  obtain ⟨x,a,e⟩ := exists_min_image A (deg G A) h
  exact ⟨_,a,lower e⟩

omit [DecidableEq V] in
theorem has_edge (p : 0 < size G A) : ∃ x ∈ A, (nbr G A x).Nonempty := by
  by_contra! h
  have e : size G A ≤ 0 * A.card := upper fun i a => by rw [deg,h i a,card_empty]
  omega

theorem many (s : Bags G U L) (a : L.Nonempty) (d : 0 < k)
    (u : 64*k*L.card ≤ size (quotient G) L) :
    ∃ M, Bags G U M ∧ 8*k ≤ M.card ∧ M.card ≤ 65*k ∧
      32*k*M.card ≤ size (quotient G) M + 192*k^2 := by
  obtain ⟨M,z,w,_⟩ := reduce (f := 0) s (card_pos.mpr a) u
  have p := w.large
  have e := w.balance
  rw [Nat.add_zero] at e
  have v : 0 < size (quotient G) M := by
    rw [e]
    exact Nat.add_pos_left (Nat.mul_pos (by omega) p) _
  obtain ⟨B,b,j,c⟩ := has_edge v
  have l : 1 < M.card := one_lt_card.mpr ⟨_,b,_,(mem_nbr.mp c).1,(mem_nbr.mp c).2.ne⟩
  have t := w.twice l b c
  have q := (deg_lt (G := quotient G) c).trans (deg_lt (G := quotient G) b)
  have small : z < 2*M.card := by omega
  obtain ⟨A,h,m⟩ := minimum (quotient G) (card_pos.mp p)
  rw [e] at m
  have ceil := first_ceil d m small
  have floor : 32*k ≤ deg (quotient G) M A := by
    by_contra! e
    have t := w.minimal (M.erase A) (w.toBags.restrict (erase_subset _ _))
      (by rw [card_erase_of_mem h]; omega) (by
        have i := w.balance
        rw [erase_size _ h,← card_erase_add_one h,Nat.mul_add,Nat.mul_one] at i
        omega)
    exact (card_erase_lt_of_mem h).not_ge t
  refine ⟨nbr (quotient G) M A,w.toBags.restrict nbr_sub,
    le_trans (by omega : 8*k ≤ 32*k) floor,ceil,?_⟩
  have r : 32*k*deg (quotient G) M A ≤
      size (quotient G) (nbr (quotient G) M A) :=
    lower fun _ m => by have := w.twice l h m; omega
  exact r.trans (Nat.le_add_right _ _)

end GIE.Density
