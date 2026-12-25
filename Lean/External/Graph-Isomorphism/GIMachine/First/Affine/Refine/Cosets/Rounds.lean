module

public import GIMachine.First.Affine.Refine.Cosets.Expand
public import GITheory.Bound.Layers.Orbit

@[expose] public section

/-!
# The capped coset loop

The empty list represents overflow, since an actual Schreier list
always contains the identity. A list of length at most the number of
completed rounds is already saturated. This allows a single loop to
decide the width comparison and retain the exact successful list.
-/

namespace GI.RAM.First.Affine.Refine.Cosets

open GI.Sift GI.Tables.Fixed

theorem saturated {G X : Type} [Group G] [DecidableEq X] (ρ : RightAction G X)
    (x : X) (s : List G) (cap i : ℕ) (hle : (stages ρ x s cap).length ≤ cap) :
    (stages ρ x s i).length ≤ cap := by
  rw [← reached_card] at hle ⊢
  apply le_trans _ hle
  apply Finset.card_le_card
  intro y hy
  obtain ⟨g,hg,rfl⟩ := (mem_reached ρ x s).mp hy
  by_contra miss
  exact hle.not_gt (strict_growth ρ x s (stages_inside _ _ _ _ _ hg) cap miss)

variable {d k : ℕ} {x : ImageTask d k} (B U : Node x)

def stage (i : ℕ) :=
  letI := B.membership
  Transversal.list B.group U.gens i

def round (cap i : ℕ) := trim cap (stage B U i)

theorem stage_full (le : B.group ≤ U.group) (cap : ℕ) (small : B.width U ≤ cap) :
    stage B U cap = (B.enumerate U le).reps := by
  let := B.membership
  have hb : (stage B U cap).length ≤ B.width U := by
    rw [B.width_exact U le]
    exact Transversal.list_length U.gens U.generated cap
  have p : (B.enumerate U le).reps <+: stage B U cap :=
    stages_extend (Transversal.right B.group) 1 U.gens small
  exact (p.sublist.eq_of_length_le (hb.trans (B.count U le).ge)).symm

theorem stage_small (le : B.group ≤ U.group) (cap : ℕ)
    (h : (stage B U cap).length ≤ cap) : B.width U ≤ cap := by
  let := B.membership
  rw [← B.count U le]
  exact saturated (Transversal.right B.group) 1 U.gens cap (B.width U) h

theorem round_eq (le : B.group ≤ U.group) (cap : ℕ) :
    round B U cap cap = if B.width U ≤ cap then (B.enumerate U le).reps else [] := by
  rw [round,trim]
  by_cases h : B.width U ≤ cap
  · have he := stage_full B U le cap h
    rw [ite_eq_left (show (stage B U cap).length ≤ cap by rw [he,B.count]; exact h),
      ite_eq_left h,he]
  · rw [ite_eq_right (mt (stage_small B U le cap) h),ite_eq_right h]

theorem round_zero (cap : ℕ) : round B U cap 0 = trim cap [1] := rfl

theorem round_succ (cap i : ℕ) :
    round B U cap (i+1) = trim cap (prune B (Sift.expand U.gens (round B U cap i))) := by
  let := B.membership
  by_cases h : (stage B U i).length ≤ cap
  · have e : round B U cap i = stage B U i := ite_eq_left h
    rw [e]
    rfl
  · have hp : stage B U i <+: stage B U (i+1) :=
      stages_extend (Transversal.right B.group) 1 U.gens (Nat.le_succ i)
    have hnext := mt (le_trans hp.length_le) h
    have e : round B U cap i = [] := ite_eq_right h
    rw [e,round,trim,ite_eq_right hnext]
    change [] = trim cap ([] : List x.P)
    exact (ite_eq_left (Nat.zero_le cap)).symm

theorem length (cap i : ℕ) : (round B U cap i).length ≤ cap := by
  rw [round,trim]
  split
  · assumption
  · exact Nat.zero_le _

end GI.RAM.First.Affine.Refine.Cosets
