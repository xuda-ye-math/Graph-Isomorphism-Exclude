module

public import GIE.Packing.Domain

@[expose] public section

/-! # A chain of distinct colors between arbitrary connected cells -/

noncomputable section
namespace GIE.Packing

open Finset GIE.Flow
open scoped Classical
variable {V : Type} [DecidableEq V] {G : SimpleGraph V}
variable {A B C S T W X Y Z : Finset V} {x y z : V} {j k t : ℕ}
variable {D E F L M : Finset (Finset V)}

theorem Network.chain (v : Network G M t) (a : A ∈ M) (b : B ∈ M)
    (p : Connect G M A B) : ∃ W, W ⊆ region M ∧ Band G.Adj t A W B := by
  induction M using Finset.strongInductionOn generalizing B with
  | _ M ih =>
    by_cases h : A = B
    · subst B
      exact ⟨A,inside a,.base (v.large A a)⟩
    obtain ⟨C,c,e,k⟩ := first_contact (Relation.ReflTransGen.stdSymm.symm _ _ p) h
    have u := erase_subset B M
    obtain ⟨W,s,r⟩ := ih _ (erase_ssubset b) (v.restrict u) (mem_erase.mpr ⟨h,a⟩)
      c (Relation.ReflTransGen.stdSymm.symm _ _ k)
    have d : Disjoint W B := by
      refine disjoint_left.mpr ?_
      intro x m n
      obtain ⟨D,l,y⟩ := mem_region.mp (s m)
      exact (mem_erase.mp l).1 (v.unique D (u l) B b _ y n)
    exact ⟨_,union_subset (s.trans (region_mono u)) (inside b),
      r.add d (v.large _ b) (v.feed _ (u c) _ b e.swap)⟩

theorem Network.survive (v : Network G M t) (a : A ∈ M) (b : B ∈ M)
    (p : Connect G M A B) (z : Z.card < t)
    (step : ∀ x ∈ S, ∀ y ∈ region M, G.Adj x y → y ∈ S ∪ Z)
    (u : A ⊆ S ∪ Z) : (S ∩ B).Nonempty := by
  obtain ⟨W,w,r⟩ := v.chain a b p
  have ht := Nat.zero_lt_of_lt z
  by_contra e
  have h : Loss B (S ∩ B) t 0 := by simp [Loss,not_nonempty_iff_eq_empty.mp e]
  have j := r.propagate ht (fun x hx y l => step x hx y (w l.2.1) l.2.2.2.2) h
  rw [Loss,inter_eq_right.mpr u,zero_add,Nat.mul_comm A.card] at j
  exact (lt_of_le_of_lt (card_le_card inter_subset_left) z).not_ge
    (Nat.le_of_mul_le_mul_right j (ht.trans_le (v.large _ a)))

end GIE.Packing
