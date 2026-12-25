module

public import GITheory.Auxiliary.SingleExponential.Coloring.Code

@[expose] public section

/-!
# Marked and numbered primitive blocks

The word at each letter starts with the membership bit. Only marked letters
need a suffix. Its length is positive, and the suffix is injective on marks
in this block. The total number of suffix bits is bounded by the marking
lemma. Every block can therefore use the same alphabet, independently of
the order and number of blocks.
-/

namespace GI.Auxiliary.SingleExponential.Coloring

open Equiv GI.Primitive

variable {X : Type*} [Fintype X] {H : Subgroup (Perm X)}

def Preserves (c : Paint X) (g : Perm X) := ∀ x, c (g x) = c x

def Distinguishing (H : Subgroup (Perm X)) (c : Paint X) :=
  ∀ g ∈ H, Preserves c g → g = 1

theorem Marks.paint (M : Marks H) :
    ∃ c : Paint X, cost c ≤ 98 * Fintype.card X ∧ Distinguishing H c := by
  classical
  let m := Nat.card M.S
  let h := height m
  have hm : m ≤ Fintype.card X :=
    (Nat.card_le_card_of_injective (Subtype.val : M.S → X)
      Subtype.val_injective).trans_eq Nat.card_eq_fintype_card
  have hb : Fintype.card M.B ≤ m := by
    have := Nat.card_le_card_of_injective
      (fun x : M.B => (⟨x.val,M.inside x.val x.property⟩ : M.S))
      (fun _ _ he => Subtype.ext (congrArg (Subtype.val : M.S → X) he))
    rwa [Nat.card_eq_fintype_card (α := M.B)] at this
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card M.B ≤ Fintype.card (Fin h → Bool) by
      simpa [h] using hb.trans (height_bound m).le)
  let w (x : X) := if hx : x ∈ M.B then List.ofFn (e ⟨x,hx⟩) else []
  let c (x : X) := decide (x ∈ M.S) :: w x
  have hw (x : X) : (w x).length = if x ∈ M.B then h else 0 := by
    by_cases hx : x ∈ M.B <;> simp [w,hx]
  refine ⟨c,?_,?_⟩
  · have hsum : cost c = M.B.card * h + Fintype.card X := by
      simp only [cost,c,List.length_cons,hw,Finset.sum_add_distrib,← Finset.sum_filter]
      simp
    have hh : h * M.B.card ≤ 97*m := M.budget
    rw [hsum,Nat.mul_comm]
    omega
  · intro g hg he
    have heq (x : X) := List.cons.inj (he x)
    refine M.fixed g hg (fun x => ?_) (fun x hx => ?_)
    · simpa [eq_iff_iff] using (heq x).1.symm
    · have hwx : w (g x) = w x := (heq x).2
      have hne : 0 < h := height_pos _
      have hgx : g x ∈ M.B := by
        by_contra ht
        have hlen := congrArg List.length hwx
        rw [hw,hw,ite_eq_right ht,ite_eq_left hx] at hlen
        omega
      rw [show w (g x) = List.ofFn (e ⟨g x,hgx⟩) by simp [w,hgx],
        show w x = List.ofFn (e ⟨x,hx⟩) by simp [w,hx]] at hwx
      exact congrArg Subtype.val (e.injective (List.ofFn_injective hwx))

theorem primitive [DecidableEq X] (hp : (action H).Primitive)
    (ha : ¬(1024 ≤ Fintype.card X ∧ alternatingGroup X ≤ H)) :
    ∃ c : Paint X, cost c ≤ 98 * Fintype.card X ∧ Distinguishing H c := by
  by_cases hs : 1024 ≤ Fintype.card X
  · obtain ⟨M⟩ := marks hp (fun e => ha ⟨hs,e⟩)
    exact M.paint
  refine Marks.paint (H := H) ⟨Set.univ,Finset.univ,fun x _ => Set.mem_univ _,?_,?_⟩
  · rw [Nat.card_congr (Equiv.Set.univ X),Nat.card_eq_fintype_card,Finset.card_univ]
    exact Nat.mul_le_mul_right _ (by
      have he := Nat.log_mono_right (b := 2) (show Fintype.card X ≤ 2^10 by omega)
      rw [Nat.log_pow (by decide)] at he
      unfold height
      omega)
  · intro g _ _ he
    exact Perm.ext fun x => he x (Finset.mem_univ x)

end GI.Auxiliary.SingleExponential.Coloring
