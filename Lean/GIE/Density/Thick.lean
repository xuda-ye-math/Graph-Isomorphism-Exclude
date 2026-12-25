module

public import GIE.Density.Reduced

@[expose] public section

/-! # A system of connected bags with many common neighbors -/

noncomputable section
namespace GIE.Density

open Finset GIE.Flow GIE.Packing
open scoped Classical
variable {V : Type} {G : SimpleGraph V}
variable {A B C S T W U X Y Z : Finset V} {x y z : V} {h k : ℕ}
variable [DecidableEq V]
variable {M N L : Finset (Finset V)}

structure Thick (G : SimpleGraph V) (U : Finset V) (k : ℕ)
    (M : Finset (Finset V)) : Prop extends Bags G U M where
  order : 2*k ≤ M.card
  rich : ∀ A ∈ M, ∀ B ∈ M,
    2*k ≤ (nbr (quotient G) M A ∩ nbr (quotient G) M B).card

theorem dense_bags (hk : 0 < k) (s : U.Nonempty) (u : 64*k*U.card ≤ size G U) :
    ∃ M, Thick G U k M := by
  obtain ⟨L,b,l,c,e⟩ := many (bags G U)
    (card_pos.mp (by rw [atoms_card]; exact card_pos.mpr s)) hk
    (by rw [atoms_card,atoms_size]; exact u)
  obtain ⟨M,z,w,j⟩ := reduce b l e
  have a := w.large
  have f := w.balance
  have r : 0 < M.card := by omega
  have p := second_floor a (by omega : 32*k*M.card ≤ size (quotient G) M + 192*k^2)
    (size_lt (quotient G) (card_pos.mp r))
  obtain ⟨A,v,d⟩ := minimum (quotient G) (card_pos.mp r)
  have h := second_ceil hk r (j.trans c) ((Nat.add_le_add_right d _).trans_eq f)
  let H := nbr (quotient G) M A
  have high (B) (u : B ∈ H) : H.card + 2*k ≤ 2 * deg (quotient G) H B := by
    have y := w.twice p v u
    change H.card < 30*k + z at h
    change 32*k+z < 2+2*deg (quotient G) H B at y
    omega
  have order : 2*k ≤ H.card := by
    by_contra! low
    have t := w.minimal (M.erase A) (w.toBags.restrict (erase_subset _ _))
      (by rw [card_erase_of_mem v]; omega) (by
        rw [erase_size _ v,← card_erase_add_one v,Nat.mul_add,Nat.mul_one] at f
        change deg (quotient G) M A < 2*k at low
        omega)
    exact (card_erase_lt_of_mem v).not_ge t
  refine ⟨H,⟨w.toBags.restrict nbr_sub,order,?_⟩⟩
  intro B u C o
  have i := high B u
  have l := high C o
  have q := card_union_add_card_inter (nbr (quotient G) H B) (nbr (quotient G) H C)
  have m : (nbr (quotient G) H B ∪ nbr (quotient G) H C).card ≤ H.card :=
    card_le_card (union_subset nbr_sub nbr_sub)
  unfold deg at i l
  omega

end GIE.Density
