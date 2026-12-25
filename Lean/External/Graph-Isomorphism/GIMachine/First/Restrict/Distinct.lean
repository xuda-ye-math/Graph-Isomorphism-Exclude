module

public import GIMachine.First.Restrict.Suffix
public import GITheory.Group.Sift.Orbit

@[expose] public section

/-!
# Keeping the first occurrence of each image

Orbit numbering depends on the order in the transversal. A bounded
comparison against all earlier positions gives the same order as the
recursive pruning rule used by the group algorithm.
-/

namespace GI.RAM.First.Restrict

open Formula

def Earliest (xs : List ℕ) (i : Fin xs.length) : Prop :=
  ∀ j : Fin xs.length, j < i → xs.get j ≠ xs.get i

instance (xs : List ℕ) (i : Fin xs.length) : Decidable (Earliest xs i) := by
  unfold Earliest
  infer_instance

def keep (xs : List ℕ) (i : Fin xs.length) : List ℕ :=
  if Earliest xs i then [xs.get i] else []

def distinct (xs : List ℕ) := (List.ofFn (keep xs)).flatten

theorem first_keep (x : ℕ) (xs : List ℕ) : keep (x :: xs) 0 = [x] := by
  have he : Earliest (x :: xs) 0 := fun j h => False.elim ((Fin.not_lt_zero j) h)
  rw [keep, ite_eq_left he, List.get_cons_zero]

theorem later_keep (x : ℕ) (xs : List ℕ) (i : Fin xs.length) :
    keep (x :: xs) i.succ = (keep xs i).filter (fun y => decide (y ≠ x)) := by
  have e : Earliest (x :: xs) i.succ ↔ x ≠ xs.get i ∧ Earliest xs i := by
    unfold Earliest
    erw [Fin.forall_fin_succ]
    simp only [List.get_cons_zero, show 0 < i.succ from Nat.zero_lt_succ _, true_implies, Fin.succ_lt_succ_iff]
    rfl
  by_cases h : Earliest xs i
  · by_cases hx : x = xs.get i
    · simp [keep, e, h, hx]
    · rw [keep, ite_eq_left (e.mpr ⟨hx, h⟩), keep, ite_eq_left h]
      rw [List.filter_cons, decide_eq_true (Ne.symm hx)]
      rfl
  · simp [keep, e, h]

theorem distinct_cons (x : ℕ) (xs : List ℕ) :
    distinct (x :: xs) = x :: (distinct xs).filter (fun y => decide (y ≠ x)) := by
  rw [distinct, List.ofFn_succ, List.flatten_cons, first_keep, distinct, List.filter_flatten,
    List.map_ofFn]
  simp only [later_keep, Function.comp_def, List.singleton_append]

theorem distinct_prune {G : Type} [Group G] {n : ℕ} (ρ : RightAction G (Fin n))
    (i : Fin n) (l : List G) :
    distinct (l.map (fun g => (ρ.act i g).val)) =
      (Sift.prune ρ i l).map (fun g => (ρ.act i g).val) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.map_cons, distinct_cons, ih, List.filter_map, Sift.prune, List.map_cons]
    simp only [Function.comp_def, ne_eq, Fin.val_inj]

def prior (xs : List ℕ) (i : Fin xs.length) : ℕ :=
  ∑ j : Fin xs.length, if j.val < i.val then
    (if xs.get j = xs.get i then 1 else 0) else 0

theorem prior_zero (xs : List ℕ) (i : Fin xs.length) : prior xs i = 0 ↔ Earliest xs i := by
  rw [prior, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)]
  simp [Earliest]

variable {α : Type} {Γ : Context α} {xs : α → List ℕ}

theorem count_num (h : Word Γ (fun a => Codec.nat.list.put (xs a))) :
    Num Γ (fun a => (xs a).length) :=
  h.headField.congr (fun _ => field_zero _ _)

theorem get_num (h : Word Γ (fun a => Codec.nat.list.put (xs a)))
    {i : (a : α) → Fin (xs a).length} (hi : Num Γ (fun a => (i a).val)) :
    Num Γ (fun a => (xs a).get (i a)) := by
  apply (h.field (hi.add (Num.const _ 1))).congr
  intro a
  change field (Codec.nat.put (xs a).length ++ fields (xs a)) ((i a).val+1) = _
  rw [field_succ, field_fields _ _ (i a).isLt]
  rfl

theorem prior_num (h : Word Γ (fun a => Codec.nat.list.put (xs a)))
    {i : (a : α) → Fin (xs a).length} (hi : Num Γ (fun a => (i a).val)) :
    Num Γ (fun a => prior (xs a) (i a)) := by
  let n := fun a => (xs a).length
  have hj := Num.finIndex Γ n
  have source := h.liftFin n
  have hy := get_num source (xs := fun z : Σ a, Fin (n a) => xs z.1) (i := Sigma.snd) hj
  have hx := (get_num h hi).liftFin n
  exact Num.sumFin (count_num h) (f := fun a j =>
    if j.val < (i a).val then (if (xs a).get j = (xs a).get (i a) then 1 else 0) else 0)
    (hj.iteLt (hi.liftFin n) (hy.iteEq hx (Num.const _ 1) (Num.const _ 0)) (Num.const _ 0))

end GI.RAM.First.Restrict
