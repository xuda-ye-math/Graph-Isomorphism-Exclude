module

public import GIE.Flow.Spread

@[expose] public section

/-! # Uniform projections and four exceptional sets -/

noncomputable section
namespace GIE.Counting

open Finset
open scoped Classical
variable {I J K : Type} {A : Finset I} {B : Finset J} {C : Finset K}
variable {f : I → J} {g : J → K} {q r s u : I → Prop} {a : I} {b : J} {m : ℕ}

theorem total [DecidableEq J] (p : ∀ i ∈ A, f i ∈ B) :
    A.card = ∑ j ∈ B, (A.filter fun i => f i = j).card := by
  simpa only [sum_const,show ∀ n : ℕ, n • (1 : ℕ) = n from Nat.mul_one] using
    (sum_fiberwise_of_maps_to p (fun _ => (1 : ℕ))).symm

structure Uniform [DecidableEq J] (A : Finset I) (B : Finset J) (f : I → J) (m : ℕ) :
    Prop where
  maps : ∀ i ∈ A, f i ∈ B
  equal : ∀ j ∈ B, (A.filter fun i => f i = j).card = m

def Rare (A : Finset I) (p : I → Prop) := 8*(A.filter p).card < A.card

namespace Uniform
variable [DecidableEq J]

theorem card (p : Uniform A B f m) : A.card = B.card * m := by
  rw [total p.maps,sum_congr rfl p.equal,sum_const]
  rfl

theorem part (p : Uniform A B f m) (v : J → Prop) [DecidablePred v] :
    Uniform (A.filter fun i => v (f i)) (B.filter v) f m := by
  refine ⟨fun i h => mem_filter.mpr ⟨p.maps _ (mem_filter.mp h).1,(mem_filter.mp h).2⟩,?_⟩
  intro j h
  rw [← p.equal _ (mem_filter.mp h).1]
  congr 1
  ext
  simp only [mem_filter]
  exact ⟨fun t => ⟨t.1.1,t.2⟩,fun t => ⟨⟨t.1,t.2.symm ▸ (mem_filter.mp h).2⟩,t.2⟩⟩

theorem lift (p : Uniform A B f m) (pos : 0 < m) {v : J → Prop} (h : Rare B v) :
    Rare A (fun i => v (f i)) := by
  rw [Rare,(p.part v).card,p.card,← Nat.mul_assoc]
  exact Nat.mul_lt_mul_of_pos_right h pos

end Uniform

theorem rare_escape (e : Rare A q) (h : Rare A r) (t : Rare A s) (v : Rare A u) :
    ∃ a ∈ A, ¬q a ∧ ¬r a ∧ ¬s a ∧ ¬u a := by
  classical
  have a := card_union_le (A.filter q) (A.filter r)
  have b := card_union_le (A.filter s) (A.filter u)
  have c := card_union_le (A.filter q ∪ A.filter r) (A.filter s ∪ A.filter u)
  unfold Rare at *
  obtain ⟨x,p,n⟩ := exists_mem_notMem_of_card_lt_card
    (show ((A.filter q ∪ A.filter r) ∪ (A.filter s ∪ A.filter u)).card < A.card by omega)
  simp only [mem_union,mem_filter,p,true_and,not_or] at n
  exact ⟨x,p,n.1.1,n.1.2,n.2⟩

end GIE.Counting
