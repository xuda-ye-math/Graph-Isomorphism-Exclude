module

public import GITheory.Group.Sift.Orbit

@[expose] public section

/-!
# Choosing the first representative in each coset

The recursive pruning operation can be implemented by testing every
earlier list position. This characterization works for any action and
preserves the original list order.
-/

namespace GI.RAM.First.Affine.Refine.Cosets

variable {H X : Type} [Group H] (ρ : RightAction H X) (x : X)

def Fresh (xs : List H) (i : Fin xs.length) : Prop :=
  ∀ j : Fin xs.length, j < i → ρ.act x (xs.get j) ≠ ρ.act x (xs.get i)

variable [DecidableEq X]

instance (xs : List H) (i : Fin xs.length) : Decidable (Fresh ρ x xs i) := by
  unfold Fresh
  infer_instance

def keep (xs : List H) (i : Fin xs.length) : List H :=
  if Fresh ρ x xs i then [xs.get i] else []

theorem head_keep (r : H) (xs : List H) : keep ρ x (r :: xs) 0 = [r] := by
  have he : Fresh ρ x (r :: xs) 0 := fun j h => False.elim ((Fin.not_lt_zero j) h)
  rw [keep,ite_eq_left he,List.get_cons_zero]

theorem tail_keep (r : H) (xs : List H) (i : Fin xs.length) :
    keep ρ x (r :: xs) i.succ =
      (keep ρ x xs i).filter (fun y => decide (ρ.act x y ≠ ρ.act x r)) := by
  have e : Fresh ρ x (r :: xs) i.succ ↔
      ρ.act x r ≠ ρ.act x (xs.get i) ∧ Fresh ρ x xs i := by
    unfold Fresh
    erw [Fin.forall_fin_succ]
    simp only [List.get_cons_zero,show 0 < i.succ from Nat.zero_lt_succ _,true_implies,
      Fin.succ_lt_succ_iff]
    rfl
  by_cases h : Fresh ρ x xs i
  · by_cases hr : ρ.act x r = ρ.act x (xs.get i)
    · rw [keep,ite_eq_right (fun he => (e.mp he).1 hr),keep,ite_eq_left h,
        List.filter_cons,decide_eq_false (not_not.mpr hr.symm)]
      rfl
    · rw [keep,ite_eq_left (e.mpr ⟨hr,h⟩),keep,ite_eq_left h,
        List.filter_cons,decide_eq_true (Ne.symm hr)]
      rfl
  · rw [keep,ite_eq_right (fun he => h (e.mp he).2),keep,ite_eq_right h]
    rfl

theorem prune_eq (xs : List H) : Sift.prune ρ x xs = (List.ofFn (keep ρ x xs)).flatten := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [Sift.prune,ih,List.filter_flatten,List.map_ofFn,List.ofFn_succ,List.flatten_cons,
      head_keep]
    simp only [Function.comp_def,tail_keep,List.singleton_append]

end GI.RAM.First.Affine.Refine.Cosets
