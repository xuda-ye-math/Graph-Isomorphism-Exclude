module

public import GIE.Seeds.Requests

@[expose] public section

/-! # The four obstructions at maximum cardinality -/

noncomputable section
namespace GIE.Seeds

open Finset GIE.Flow GIE.Packing GIE.Pieces GIE.Closure GIE.Saturation GIE.Trees
open scoped Classical
variable {n : ℕ} {x y z u v w a b : Fin n} {D E F S U A B : Finset (Fin n)}

namespace Setup

variable (P : Setup n)

variable {P} {k : ℕ} {a b d : Triple n} {L : Finset (Triple n)}

theorem Plan.extend (o : P.Plan k L) (h : P.Hinge k a)
    (t : P.ordered a ∉ L.image P.ordered) (e : pivot a ∉ L.image pivot)
    (l : ¬P.refuse k L a.1 (pivot a)) (r : ¬P.refuse k L a.2.1 (pivot a)) :
    P.Plan k (insert a L) := by
  have m : a ∉ (L : Set (Triple n)) := fun u => e (mem_image_of_mem pivot u)
  constructor
  · intro i u
    rcases mem_insert.mp u with rfl | v
    · exact h
    · exact o.hinges _ v
  · rw [coe_insert,Set.injOn_insert m,← coe_image]
    exact ⟨o.simple,t⟩
  · rw [coe_insert,Set.injOn_insert m,← coe_image]
    exact ⟨o.fresh,e⟩
  · intro D d
    by_cases b : P.leftEnd a = D ∨ P.rightEnd a = D
    · rw [tips_add b]
      rcases b with rfl|rfl
      · exact Classical.byContradiction fun n => l (.inr n)
      · exact Classical.byContradiction fun n => r (.inr n)
    rw [tips_eq b]
    exact o.permits _ d

def Stuck (P : Setup n) (k : ℕ) (L : Finset (Triple n)) := ∀ a, P.Hinge k a →
  P.ordered a ∈ L.image P.ordered ∨ pivot a ∈ L.image pivot ∨
    P.refuse k L a.1 (pivot a) ∨ P.refuse k L a.2.1 (pivot a)

theorem maximal (P : Setup n) (k : ℕ) : ∃ L, P.Plan k L ∧ P.Stuck k L := by
  let R := univ.filter (P.Plan k)
  have u : R.Nonempty := ⟨∅,mem_filter.mpr ⟨mem_univ _,Plan.empty P k⟩⟩
  obtain ⟨L,m,e⟩ := exists_max_image R Finset.card u
  have s := (mem_filter.mp m).2
  refine ⟨L,s,fun a v => ?_⟩
  by_contra! w
  obtain ⟨b,c,l,r⟩ := w
  have j := e _ (mem_filter.mpr ⟨mem_univ _,s.extend v b c l r⟩)
  rw [card_insert_of_notMem (fun u => c (mem_image_of_mem _ u))] at j
  exact (Nat.not_succ_le_self _) j

end Setup

end GIE.Seeds
