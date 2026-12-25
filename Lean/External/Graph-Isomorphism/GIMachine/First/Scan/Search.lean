module

public import GIMachine.First.Scan.Interface

@[expose] public section

/-!
# Simulating bounded image search on the two visible columns

Products retain both coordinates. Equality in the image is tested on the
second permutation only. The first coordinates of equal images may differ,
so the order of pruning determines the exact lifts returned.
-/

namespace GI.RAM.First.Scan

open GI.Tables
open GI.Faithful (Perm)

abbrev Pair (s q : ℕ) := Perm s × Perm q

variable {s q : ℕ}

def prune : Columns s q → Columns s q
  | [] => []
  | r :: xs => r :: (prune xs).filter (fun y => decide (y.2 ≠ r.2))

def grow (gs xs : Columns s q) := prune (Sift.expand gs xs)

def step (gs : Columns s q) (cap : ℕ) : Option (Columns s q) → Option (Columns s q)
  | none => none
  | some xs =>
    let ys := grow gs xs
    if ys.length ≤ xs.length then some xs
    else if ys.length ≤ cap then some ys
    else none

def seed (s q cap : ℕ) : Option (Columns s q) := if cap = 0 then none else some [1]

def state (gs : Columns s q) (cap n : ℕ) := (step gs cap)^[n] (seed s q cap)

theorem state_length (gs : Columns s q) (cap n : ℕ) :
    ((state gs cap n).getD []).length ≤ cap := by
  induction n with
  | zero =>
    rw [state, Function.iterate_zero_apply, seed]
    split
    · exact Nat.zero_le _
    · change 1 ≤ cap
      omega
  | succ n ih =>
    rw [state, Function.iterate_succ_apply']
    change ((step gs cap (state gs cap n)).getD []).length ≤ cap
    cases he : state gs cap n with
    | none => exact Nat.zero_le _
    | some xs =>
      rw [he] at ih
      simp only [step]
      split_ifs
      · exact ih
      · exact ‹(grow gs xs).length ≤ cap›
      · exact Nat.zero_le _

variable {G : Type} [Group G] (ρ : RightAction G (Fin q)) (v : G →* Perm s)

theorem image_eq (g h : G) :
    (Image.action ρ).act 1 g = (Image.action ρ).act 1 h ↔ ρ.toPerm g = ρ.toPerm h := by
  have he (a : G) : (Image.action ρ).act 1 a = (ρ.toPerm a)⁻¹ := by
    change ρ.actEquiv a * 1 = _
    rw [mul_one]
    ext i
    rw [RightAction.actEquiv_apply, RightAction.inv_toPerm_apply]
  rw [he, he, inv_inj]

theorem prune_map (xs : List G) :
    prune (xs.map (v.prod ρ.toPerm)) =
      (Sift.prune (Image.action ρ) 1 xs).map (v.prod ρ.toPerm) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [List.map_cons, prune, ih, List.filter_map, Sift.prune, List.map_cons]
    simp only [Function.comp_def, MonoidHom.prod_apply, ne_eq, image_eq]
    congr 3

theorem grow_map (gs xs : List G) :
    grow (gs.map (v.prod ρ.toPerm)) (xs.map (v.prod ρ.toPerm)) =
      (Bounded.expandOnce (Image.action ρ) 1 gs xs).map (v.prod ρ.toPerm) := by
  rw [grow, Bounded.expandOnce, ← prune_map]
  simp only [Sift.expand, Sift.letters, List.map_append, List.flatMap_map, List.map_flatMap,
    List.map_map, Function.comp_def, map_inv, map_mul]

theorem search_eq (gs : List G) (cap fuel : ℕ) (xs : List G)
    (hb : xs.length ≤ cap) (hf : cap < fuel + xs.length) :
    (step (gs.map (v.prod ρ.toPerm)) cap)^[fuel] (some (xs.map (v.prod ρ.toPerm))) =
      (Bounded.search (Image.action ρ) 1 gs cap fuel xs).map (List.map (v.prod ρ.toPerm)) := by
  induction fuel generalizing xs with
  | zero => omega
  | succ fuel ih =>
    let next := Bounded.expandOnce (Image.action ρ) 1 gs xs
    let f := step (gs.map (v.prod ρ.toPerm)) cap
    have hs : f (some (xs.map (v.prod ρ.toPerm))) =
        if next.length ≤ xs.length then some (xs.map (v.prod ρ.toPerm))
        else if next.length ≤ cap then some (next.map (v.prod ρ.toPerm)) else none := by
      simp only [f, step, grow_map, List.length_map, next]
    change f^[fuel+1] _ = _
    rw [Function.iterate_succ_apply, hs, Bounded.search]
    by_cases h : next.length ≤ xs.length
    · rw [ite_eq_left h, ite_eq_left h]
      rw [ite_eq_left h] at hs
      exact Function.iterate_fixed hs _
    rw [ite_eq_right h, ite_eq_right h]
    by_cases hl : next.length ≤ cap
    · rw [ite_eq_left hl, ite_eq_left hl]
      exact ih next hl (by omega)
    rw [ite_eq_right hl, ite_eq_right hl]
    exact Function.iterate_fixed (show f none = none from rfl) _

theorem state_eq (gs : List G) (cap : ℕ) :
    state (gs.map (v.prod ρ.toPerm)) cap cap =
      (Image.list ρ gs cap).map (List.map (v.prod ρ.toPerm)) := by
  by_cases h : cap = 0
  · subst cap; rfl
  rw [state, seed, ite_eq_right h, Image.list, Bounded.representatives,
    ← search_eq ρ v gs cap cap [1] (by simp; omega) (by simp)]
  simp
  rfl

end GI.RAM.First.Scan
