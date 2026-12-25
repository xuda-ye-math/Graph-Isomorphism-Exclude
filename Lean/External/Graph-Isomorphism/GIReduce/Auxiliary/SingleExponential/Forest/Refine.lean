module

public import GIReduce.Auxiliary.SingleExponential.Forest.History
public import GIReduce.Auxiliary.SingleExponential.Replay.TreeAction
public import GITheory.Auxiliary.SingleExponential.Forest.Imprimitive

@[expose] public section

/-!
# Deterministic invariant refinement

Enumerate all masks and keep those whose whole orbit can be inserted.
A nontrivial block of a local action supplies such a mask. Taking the
first available mask increases the number of nodes, so two rounds per
letter suffice, including rounds in which the state is already final.
-/

noncomputable section
namespace GI.Auxiliary.SingleExponential.Forest

open Recursion
open scoped Classical

def allMasks (q : Instance) :=
  Tables.Subset.choices q.D.letters.points q.D.letters.points.length

theorem mem_allMasks (q : Instance) (r : Finset q.X) : r ∈ allMasks q := by
  apply (Tables.Subset.mem_choices _ q.D.letters.full).mpr
  rw [← List.toFinset_card_of_nodup q.D.letters.distinct]
  exact Finset.card_le_card fun a _ => List.mem_toFinset.mpr (q.D.letters.full a)

namespace Refine

variable {q : Instance} (x : Frame history q) (T : Tree q.X)

def seeds := (allMasks q).filter (fun r => decide (T.Insertion (group x) (Tree.orbit (group x) r)))

theorem seed (r : Finset q.X) :
    r ∈ seeds x T ↔ T.Insertion (group x) (Tree.orbit (group x) r) := by
  simp only [seeds,List.mem_filter,mem_allMasks,true_and,decide_eq_true_eq]

theorem first (h : seeds x T ≠ []) :
    T.Insertion (group x) (Tree.orbit (group x) ((seeds x T).head h)) :=
  (seed x T _).mp (List.head_mem h)

def advance := if h : seeds x T ≠ [] then (first x T h).extend else T

theorem step (hv : group x ≤ T.aut) : T.Step (group x) (advance x T) (group x) := by
  unfold advance
  split
  · rename_i h
    exact ((first x T h).refinement le_rfl).relabel
      ((first x T h).valid hv (fun _ hg _ => Tree.stable_orbit hg))
  exact (Tree.Refines.cut _ le_rfl).relabel hv

theorem grows (h : seeds x T ≠ []) : T.nodes.card < (advance x T).nodes.card := by
  rw [advance,dite_eq_left h]
  refine Finset.card_lt_card ⟨fun _ => (first x T h).old,fun he => ?_⟩
  exact (first x T h).strict ⟨_,Tree.self_orbit _ _⟩
    (Finset.Subset.antisymm he (fun _ => (first x T h).old))

def state : ℕ → Tree q.X
  | 0 => tree x
  | n+1 => advance x (state n)

theorem free (n : ℕ) : (tree x).Step (group x) (state x n) (group x) := by
  induction n with
  | zero => exact (Tree.Refines.cut _ le_rfl).relabel x.valid
  | succ n ih => exact ih.trans (step x _ ih.valid)

theorem progress (n : ℕ) (h : seeds x (state x n) ≠ []) : n ≤ (state x n).nodes.card := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    have he : seeds x (state x n) ≠ [] := by
      intro he
      exact h (by rw [state,advance,dite_eq_right (not_not.mpr he),he])
    exact Nat.succ_le_of_lt ((ih he).trans_lt (grows x _ he))

abbrev result : Tree q.X := state x (2 * q.degree)

theorem complete : seeds x (result x) = [] := by
  by_contra h
  exact (lt_irrefl _ ((progress x _ h).trans_lt ((grows x _ h).trans_le
    (advance x (result x)).count)))

theorem primitive {u : Finset q.X} (hu : u ∈ (result x).active (group x)) :
    (Primitive.action ((result x).image (group x) u)).Primitive := by
  by_contra hp
  obtain ⟨A,hc,he,hb⟩ := block_of_imprimitive ((result x).mem_active.mp hu).2 hp
  have hd := Tree.insert_orbit (free x _).valid hu
    (Tree.join_patch ((result x).active_node hu) hc he) hb
  exact List.ne_nil_of_mem ((seed x _ _).mpr hd) (complete x)

def frame : Frame history q := {x with forest := result x, valid := (free x _).valid}

end Refine
end GI.Auxiliary.SingleExponential.Forest
