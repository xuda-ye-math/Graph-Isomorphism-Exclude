module

public import GIMachine.First.Scan.Columns

@[expose] public section

/-!
# Earliest occurrence in the image

For each position the machine compares the second permutation to every
earlier one. A zero count emits both original permutations. This yields
the same ordered representatives as recursive pruning.
-/

namespace GI.RAM.First.Scan

open Formula Tables

variable {s q : ℕ}

def FirstSeen (xs : Columns s q) (i : Fin xs.length) : Prop :=
  ∀ j : Fin xs.length, j < i → (xs.get j).2 ≠ (xs.get i).2

instance (xs : Columns s q) (i : Fin xs.length) : Decidable (FirstSeen xs i) := by
  unfold FirstSeen
  infer_instance

def keep (xs : Columns s q) (i : Fin xs.length) : Columns s q :=
  if FirstSeen xs i then [xs.get i] else []

theorem head_keep (r : Pair s q) (xs : Columns s q) : keep (r :: xs) 0 = [r] := by
  have he : FirstSeen (r :: xs) 0 := fun j h => False.elim ((Fin.not_lt_zero j) h)
  rw [keep, ite_eq_left he, List.get_cons_zero]

theorem tail_keep (r : Pair s q) (xs : Columns s q) (i : Fin xs.length) :
    keep (r :: xs) i.succ = (keep xs i).filter (fun y => decide (y.2 ≠ r.2)) := by
  have e : FirstSeen (r :: xs) i.succ ↔ r.2 ≠ (xs.get i).2 ∧ FirstSeen xs i := by
    unfold FirstSeen
    erw [Fin.forall_fin_succ]
    simp only [List.get_cons_zero, show 0 < i.succ from Nat.zero_lt_succ _, true_implies,
      Fin.succ_lt_succ_iff]
    rfl
  by_cases h : FirstSeen xs i
  · by_cases hr : r.2 = (xs.get i).2
    · rw [keep, ite_eq_right (fun he => (e.mp he).1 hr), keep, ite_eq_left h,
        List.filter_cons, decide_eq_false (not_not.mpr hr.symm)]
      rfl
    · rw [keep, ite_eq_left (e.mpr ⟨hr,h⟩), keep, ite_eq_left h,
        List.filter_cons, decide_eq_true (Ne.symm hr)]
      rfl
  · rw [keep, ite_eq_right (fun he => h (e.mp he).2), keep, ite_eq_right h]
    rfl

theorem prune_eq (xs : Columns s q) : prune xs = (List.ofFn (keep xs)).flatten := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [prune, ih, List.filter_flatten, List.map_ofFn, List.ofFn_succ, List.flatten_cons, head_keep]
    simp only [Function.comp_def, tail_keep, List.singleton_append]

def prior (xs : Columns s q) (i : Fin xs.length) : ℕ :=
  ∑ j : Fin xs.length, if j.val < i.val then
    (if distance (xs.get j).2 (xs.get i).2 = 0 then 1 else 0) else 0

theorem prior_zero (xs : Columns s q) (i : Fin xs.length) : prior xs i = 0 ↔ FirstSeen xs i := by
  rw [prior, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)]
  simp [FirstSeen, distance_eq]

variable {α : Type} {Γ : Context α} {p x : α → ℕ}
    {xs : (a : α) → Columns (p a) (x a)}

theorem Batch.prior_num (h : Batch Γ xs) (hp : Num Γ p) (hx : Num Γ x)
    {i : (a : α) → Fin (xs a).length} (hi : Num Γ (fun a => (i a).val)) :
    Num Γ (fun a => prior (xs a) (i a)) := by
  let n := fun a => (xs a).length
  have f := (h.entries hp hx).right
  have g := (h.get hp hx hi).right.liftFin n
  have eq := (f.distance_num g (hx.liftFin n)).iteEq (Num.const _ 0) (Num.const _ 1) (Num.const _ 0)
  exact Num.sumFin h.count (f := fun a j => if j.val < (i a).val then
    (if distance ((xs a).get j).2 ((xs a).get (i a)).2 = 0 then 1 else 0) else 0)
    ((Num.finIndex Γ n).iteLt (hi.liftFin n) eq (Num.const _ 0))

theorem flatten_bits {β : Type} (c : β → Bits) (l : List (List β)) :
    l.flatten.flatMap c = (l.map (List.flatMap c)).flatten := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.flatten_cons, List.map_cons, List.flatten_cons, List.flatMap_append, ih]

theorem Batch.pruned (h : Batch Γ xs) (hp : Num Γ p) (hx : Num Γ x) :
    Batch Γ (fun a => prune (xs a)) := by
  let n := fun a => (xs a).length
  let Δ := Γ.bindFin n
  let c := fun a => (Packet.columnCodec (p a) (x a)).put
  have data := (h.entries hp hx).word
  have counts := (h.liftFin n).prior_num (hp.liftFin n) (hx.liftFin n) (i := Sigma.snd)
    (Num.finIndex Γ n)
  have lengths : Num Δ (fun z => (keep (xs z.1) z.2).length) := by
    apply (counts.iteEq (Num.const Δ 0) (Num.const Δ 1) (Num.const Δ 0)).congr
    intro z
    simp only [prior_zero, keep]
    split <;> rfl
  have selected : Word Δ (fun z => (keep (xs z.1) z.2).flatMap (c z.1)) := by
    apply (Word.iteEq counts (Num.const Δ 0) data (Word.const Δ [])).congr
    intro z
    simp only [prior_zero, keep]
    split
    · rw [List.flatMap_singleton]
    · rfl
  have len := Num.sumFin h.count (f := fun a i => (keep (xs a) i).length) lengths
  have bits := Word.tabulateFin h.count (f := fun a i => (keep (xs a) i).flatMap (c a)) selected
  apply (len.put.append bits).congr
  intro a
  change _ = Codec.nat.put (prune (xs a)).length ++ (prune (xs a)).flatMap (c a)
  rw [prune_eq, List.length_flatten, List.map_ofFn, Fin.sum_ofFn, flatten_bits, List.map_ofFn]
  rfl

end GI.RAM.First.Scan
