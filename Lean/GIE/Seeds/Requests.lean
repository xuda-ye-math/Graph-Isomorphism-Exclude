module

public import GIE.Seeds.Hinge

@[expose] public section

/-! # A family of hinges with separate matching problems at its endpoints -/

noncomputable section
namespace GIE.Seeds

open Finset GIE.Flow GIE.Packing GIE.Pieces GIE.Closure GIE.Saturation GIE.Trees
open scoped Classical
variable {n : ℕ} {x y z u v w a b : Fin n} {D E F S U A B : Finset (Fin n)}

namespace Setup

variable (P : Setup n)

def tips (L : Finset (Triple n)) (D : Finset (Fin n)) :=
  (L.filter (fun a => P.leftEnd a = D ∨ P.rightEnd a = D)).image pivot

def refuse (k : ℕ) (L : Finset (Triple n)) (x : Fin n) :=
  P.fails k (P.part x) (P.tips L (P.part x))

structure Plan (P : Setup n) (k : ℕ) (L : Finset (Triple n)) : Prop where
  hinges : ∀ a ∈ L, P.Hinge k a
  simple : Set.InjOn P.ordered ↑L
  fresh : Set.InjOn (pivot (n := n)) ↑L
  permits : ∀ D ∈ P.blocks, P.send k D (P.tips L D)

variable {P} {k : ℕ} {a : Triple n} {L : Finset (Triple n)}

theorem in_tips (l : a ∈ L) (u : P.leftEnd a = D ∨ P.rightEnd a = D) :
    pivot a ∈ P.tips L D :=
  mem_image.mpr ⟨_,mem_filter.mpr ⟨l,u⟩,rfl⟩

theorem tips_add (u : P.leftEnd a = D ∨ P.rightEnd a = D) :
    P.tips (insert a L) D = insert (pivot a) (P.tips L D) := by
  rw [tips,tips,filter_insert,ite_eq_left u,image_insert]

theorem tips_eq (u : ¬(P.leftEnd a = D ∨ P.rightEnd a = D)) :
    P.tips (insert a L) D = P.tips L D := by
  rw [tips,tips,filter_insert,ite_eq_right u]

namespace Plan

theorem empty (P : Setup n) (k : ℕ) : P.Plan k ∅ := by
  refine ⟨by simp,by simp,by simp,fun D _ => ?_⟩
  simp only [tips,filter_empty,image_empty]
  exact Routable.start _ _

theorem sum (o : P.Plan k L) :
    ∑ D ∈ P.blocks, (P.tips L D).card ≤ 2*L.card := by
  have totals (f : Triple n → Finset (Fin n)) (u : ∀ i ∈ L, f i ∈ P.blocks) :
      ∑ D ∈ P.blocks, (L.filter fun i => f i = D).card = L.card := by
    simpa only [sum_const,smul_eq_mul,Nat.mul_one] using
      sum_fiberwise_of_maps_to u (fun _ => (1 : ℕ))
  have h (D) (_ : D ∈ P.blocks) : (P.tips L D).card ≤
      (L.filter fun i => P.leftEnd i = D).card + (L.filter fun i => P.rightEnd i = D).card := by
    apply card_image_le.trans
    rw [filter_or]
    exact card_union_le _ _
  have r := sum_le_sum h
  rw [sum_add_distrib,totals _ (fun i l => (o.hinges _ l).left),
    totals _ (fun i l => (o.hinges _ l).right),← two_mul] at r
  exact r

end Plan

end Setup

end GIE.Seeds
