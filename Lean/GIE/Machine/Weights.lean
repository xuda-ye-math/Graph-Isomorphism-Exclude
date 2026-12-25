module

public import GIMachine.First.Image.Conditional
public import GIMachine.Quartic.Binary.Add
public import GIMachine.Quartic.Binary.Compare

@[expose] public section

/-! # Binary addition over records with a width bound on every partial sum -/

namespace GIE.Wire

open GI GI.RAM GI.RAM.Formula GI.RAM.First.Image GI.RAM.Quartic.Binary

theorem size_add (x y : ℕ) : (x + y).size ≤ x.size + 1 + y.size := by
  rw [Nat.size_le, Nat.add_right_comm, Nat.pow_succ]
  have hx := (Nat.lt_size_self x).trans_le
    (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_add_right x.size y.size))
  have hy := (Nat.lt_size_self y).trans_le
    (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_add_left y.size x.size))
  omega

theorem partial_width (l : List ℕ) (i : ℕ) :
    ((l.take i).sum).size ≤ (l.map fun x => x.size + 1).sum := by
  induction l generalizing i with
  | nil => simp
  | cons x l ih =>
    cases i with
    | zero => simp
    | succ i =>
      rw [List.take_succ_cons, List.sum_cons, List.map_cons, List.sum_cons]
      exact (size_add _ _).trans (Nat.add_le_add_left (ih i) _)

variable {α : Type} {Γ : Context α} {n x y : α → ℕ}

theorem sum_bits (l : α → List ℕ) (hn : Num Γ (fun a => (l a).length))
    (hf : Word (Γ.bindFin (fun a => (l a).length))
      (fun z => code ((l z.1).get z.2))) :
    Word Γ (fun a => code (l a).sum) := by
  let v := fun a i => code (((l a).take i).sum)
  let Δ := (Γ.bindFin (fun a => (l a).length)).adjoin (fun z => v z.1 z.2.val)
  have hb : Num Γ (fun a => ((l a).map fun x => x.size + 1).sum) := by
    apply (Num.sumFin (f := fun a i => ((l a).get i).size + 1) hn
      ((width hf).add (Num.const _ 1))).congr
    intro a
    rw [← Fin.sum_ofFn]
    exact congrArg List.sum (List.ofFn_getElem_eq_map (l a) (fun x => x.size + 1))
  have step : Word Δ (fun z => v z.1 (z.2.val + 1)) := by
    have prev : Word Δ (fun z => code (((l z.1).take z.2.val).sum)) := Word.input Δ none
    have arg := hf.pull (Δ := Δ) id some (fun _ _ => rfl)
    apply (add prev arg).congr
    intro z
    exact congrArg Quartic.Binary.code (List.sum_take_succ (l z.1) _ z.2.isLt).symm
  have init : Word Γ (fun a => v a 0) := Word.const Γ (code 0)
  apply (Word.iterateFin (v := v) init hn step hb
    (fun a i _ => (length _).le.trans (partial_width (l a) i))).congr
  intro a
  simp only [v, List.take_length]

theorem sum_map {β : α → Type} {l : (a : α) → List (β a)}
    (F : (a : α) → β a → ℕ) (hn : Num Γ (fun a => (l a).length))
    (hf : Word (Γ.bindFin (fun a => (l a).length))
      (fun z => code (F z.1 ((l z.1).get z.2)))) :
    Word Γ (fun a => code ((l a).map (F a)).sum) := by
  let k := fun a => ((l a).map (F a)).length
  let e := fun z : (a : α) × Fin (k a) =>
    (⟨z.1, ⟨z.2.val, by simpa only [k, List.length_map] using z.2.isLt⟩⟩ :
      (a : α) × Fin (l a).length)
  refine sum_bits _ (hn.congr fun _ => by rw [List.length_map]) ?_
  apply (hf.pull e id (fun _ _ => rfl)).congr
  intro z
  simp only [e, List.get_eq_getElem, List.getElem_map]

theorem equal_bits (hx : Word Γ (fun a => code (x a))) (hy : Word Γ (fun a => code (y a))) :
    Num Γ (fun a => bit (x a = y a)) := by
  apply (bit_and (Quartic.Binary.le hx hy) (Quartic.Binary.le hy hx)).congr
  intro a
  exact congrArg bit (propext le_antisymm_iff.symm)

end GIE.Wire
