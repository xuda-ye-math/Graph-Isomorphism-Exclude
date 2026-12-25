module

public import GIMachine.Quartic.Binary.Multiply
public import GIMachine.Quartic.Binary.Compare

@[expose] public section

/-!
# Products of input-dependent lists of integers

The sum of the operand widths plus one bounds every prefix, even
when a later zero makes the final product small. This sum is available
in unary. The product itself remains binary throughout the iteration.
-/

namespace GI.RAM.Quartic.Binary

open Formula

theorem size_product (l : List ℕ) (k : ℕ) :
    ((l.take k).prod).size ≤ (l.map Nat.size).sum + 1 := by
  induction l generalizing k with
  | nil => simp
  | cons b l ih =>
    cases k with
    | zero => simp
    | succ k =>
      rw [List.take_succ_cons,List.prod_cons,List.map_cons,List.sum_cons,Nat.add_assoc]
      exact (size_mul _ _).trans (Nat.add_le_add_left (ih k) _)

variable {α : Type} {Γ : Context α} {n x : α → ℕ}

theorem prodWord (F : ∀ a, Fin (n a) → ℕ) (hn : Num Γ n)
    (hf : Word (Γ.bindFin n) (fun z => code (F z.1 z.2))) :
    Word Γ (fun a => code (∏ i, F a i)) := by
  let l := fun a => List.ofFn (F a)
  let v := fun a i => code (((l a).take i).prod)
  let Δ := (Γ.bindFin n).adjoin (fun z => v z.1 z.2.val)
  have len (a : α) : (l a).length = n a := List.length_ofFn
  have hb : Num Γ (fun a => ((l a).map Nat.size).sum + 1) := by
    have sum := Num.sumFin (f := fun a i => (F a i).size) hn (width hf)
    exact (sum.add (Num.const _ 1)).congr fun a => by
      simp only [l,List.map_ofFn,Fin.sum_ofFn,Function.comp_apply]
  have step : Word Δ (fun z => v z.1 (z.2.val + 1)) := by
    have prev : Word Δ (fun z => code (((l z.1).take z.2.val).prod)) := Word.input Δ none
    have arg := hf.pull (Δ := Δ) id some (fun _ _ => rfl)
    apply (mul prev arg).congr
    intro z
    have h : z.2.val < (l z.1).length := by rw [len]; exact z.2.isLt
    unfold v
    rw [List.prod_take_succ _ _ h]
    simp only [l,List.getElem_ofFn,id_eq,Fin.eta]
  have init : Word Γ (fun a => v a 0) := Word.const Γ (code 1)
  apply (Word.iterateFin (v := v) init hn step hb (fun a i _ =>
    (length _).le.trans (size_product (l a) i))).congr
  intro a
  unfold v
  rw [List.take_of_length_le (len a).le]
  exact congrArg code (Fin.prod_ofFn _)

theorem prod (F : ∀ a, Fin (n a) → ℕ) (hn : Num Γ n)
    (hf : Num (Γ.bindFin n) (fun z => F z.1 z.2)) :
    Word Γ (fun a => code (∏ i, F a i)) :=
  prodWord F hn (ofNum hf)

theorem pow (hx : Word Γ (fun a => code (x a))) (hn : Num Γ n) :
    Word Γ (fun a => code (x a ^ n a)) := by
  apply (prodWord (fun a _ => x a) hn (hx.liftFin n)).congr
  intro a
  rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin]

end GI.RAM.Quartic.Binary
