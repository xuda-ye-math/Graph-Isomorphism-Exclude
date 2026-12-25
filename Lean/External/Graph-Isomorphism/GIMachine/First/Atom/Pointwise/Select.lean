module

public import GIMachine.First.Image.Lists
public import GIMachine.First.Restrict.Keep

@[expose] public section

/-!
# Filtering a visible generator list by point images

All tests inspect the numbered permutation. A separate count and emission
pass keep the input order, even for duplicate generators and duplicate
points. No closure operation is performed at this step.
-/

namespace GI.RAM.First.Atom.Pointwise

open Formula
open GI.Faithful (Perm)

variable {α : Type} {Γ : Context α} {n : α → ℕ}

private theorem count_selected {β : Type} (p : β → Bool) (l : List β) :
    (l.filter p).length = ∑ i : Fin l.length, if p (l.get i) then 1 else 0 := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.filter_cons]
    erw [Fin.sum_univ_succ]
    change (if p x then x :: l.filter p else l.filter p).length =
      (if p x then 1 else 0) + ∑ i : Fin l.length, if p (l.get i) then 1 else 0
    rw [← ih]
    by_cases h : p x = true <;> simp [h, Nat.add_comm]

private theorem emit_selected {β : Type} (p : β → Bool) (c : β → Bits) (l : List β) :
    (l.filter p).flatMap c = l.flatMap (fun g => if p g then c g else []) := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [List.filter_cons, List.flatMap_cons]
    cases p x <;> simp [ih]

theorem select {β : α → Type} {l : (a : α) → List (β a)}
    (p : (a : α) → β a → Bool) (c : (a : α) → β a → Bits)
    (hl : Num Γ (fun a => (l a).length))
    (hp : Num (Γ.bindFin fun a => (l a).length)
      (fun z => if p z.1 ((l z.1).get z.2) then 1 else 0))
    (hc : Word (Γ.bindFin fun a => (l a).length) (fun z => c z.1 ((l z.1).get z.2))) :
    Word Γ (fun a => Codec.nat.put ((l a).filter (p a)).length ++
      ((l a).filter (p a)).flatMap (c a)) := by
  have len := Num.sumFin hl (f := fun a i => if p a ((l a).get i) then 1 else 0) hp
  have out := Restrict.flatMap_word (l := l)
    (f := fun a g => if p a g then c a g else []) hl
    ((Word.iteEq hp (Num.const _ 1) hc (Word.const _ [])).congr (fun z => by
      cases p z.1 ((l z.1).get z.2) <;> simp))
  exact (len.put.append out).congr (fun a => by rw [count_selected, emit_selected])

def misses {k : ℕ} (l : List ℕ) (g : Perm k) :=
  ∑ i : Fin l.length, if Scan.value g (l.get i) = l.get i then 0 else 1

theorem misses_zero {k : ℕ} (l : List ℕ) (g : Perm k) :
    misses l g = 0 ↔ ∀ j ∈ l, Scan.value g j = j := by
  rw [misses, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)]
  simp only [Finset.mem_univ, true_implies, ite_eq_left_iff, one_ne_zero, imp_false, not_not]
  exact (List.forall_mem_iff_get (l := l) (p := fun j => Scan.value g j = j)).symm

theorem misses_num {xs : α → List ℕ} {g : (a : α) → Perm (n a)}
    (hx : Word Γ (fun a => Codec.nat.list.put (xs a))) (hg : Scan.Table Γ g) :
    Num Γ (fun a => misses (xs a) (g a)) := by
  let k := fun a => (xs a).length
  have hi := Restrict.get_num (xs := fun z : Σ a, Fin (k a) => xs z.1)
    (hx.liftFin k) (i := Sigma.snd) (Num.finIndex Γ k)
  exact Num.sumFin (Restrict.count_num hx) (f := fun a i =>
    if Scan.value (g a) ((xs a).get i) = (xs a).get i then 0 else 1)
    (((hg.liftFin k).read hi).iteEq hi (Num.const _ 0) (Num.const _ 1))

theorem selectFixed {xs : α → List ℕ} {gs : (a : α) → List (Perm (n a))}
    (hn : Num Γ n) (hg : Image.PermList Γ gs)
    (hx : Word Γ (fun a => Codec.nat.list.put (xs a))) :
    Image.PermList Γ (fun a => (gs a).filter (fun g => decide (misses (xs a) g = 0))) := by
  let k := fun a => (gs a).length
  have he := hg.entries hn
  have hm := misses_num (xs := fun z : Σ a, Fin (k a) => xs z.1) (hx.liftFin k) he
  exact select (l := gs) (fun a g => decide (misses (xs a) g = 0))
    (fun a => (Codec.permutation (n a)).put) hg.count
    ((hm.iteEq (Num.const _ 0) (Num.const _ 1) (Num.const _ 0)).congr
      (fun _ => by simp)) he

end GI.RAM.First.Atom.Pointwise
