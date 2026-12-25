module

public import GIReduce.LogSquared.Coordinates.PlaneStage

@[expose] public section

/-! # Iterate single plane removals and read their exact dimensions -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Coordinates.Native

open GI.Orthogonal GI.LogSquared.Models GI.LogSquared.Classical
open GI.FiniteAlgebra Module
namespace PlaneScan
variable {F : Type} [Field F] {n : ℕ} {A : Matrix (Fin n) (Fin n) F}

namespace Stage
variable [DecidableEq F] [Finite F] (S : Stage A)

def step := if h : 3 ≤ S.dim then S.after (S.plane h) else S

def walk (j : ℕ) := step^[j] S

theorem walk_add (j k : ℕ) : S.walk (j + k) = (S.walk j).walk k := by
  rw [Nat.add_comm]
  exact Function.iterate_add_apply step k j S

theorem walk_zero : S.walk 0 = S := rfl

theorem walk_succ (j : ℕ) (h : 3 ≤ (S.walk j).dim) :
    S.walk (j+1) = (S.walk j).after ((S.walk j).plane h) := by
  rw [walk_add]
  change (S.walk j).step = _
  rw [step,dite_eq_left h]

theorem walk_dim (j : ℕ) (hj : 2*j < S.dim) : (S.walk j).dim + 2*j = S.dim := by
  induction j with
  | zero => simp only [walk_zero,mul_zero,add_zero]
  | succ j ih =>
    have hu := ih (by omega)
    have h : 3 ≤ (S.walk j).dim := by omega
    rw [walk_succ S j h]
    have := after_dim (S.walk j) ((S.walk j).plane h)
    omega

def vectors := S.table.rows.map S.embed

omit [Finite F] in
theorem vectors_after (P : Plane S.Q) : (S.after P).vectors.Sublist S.vectors := by
  have h : ((tail S.table.rows P).map Subtype.val).Sublist S.table.rows := by
    rw [tail_map]
    exact List.filter_sublist
  have w := h.map S.embed
  rw [List.map_map] at w
  exact w

theorem walk_vectors (j : ℕ) : (S.walk j).vectors.Sublist S.vectors := by
  induction j with
  | zero => exact List.Sublist.refl _
  | succ j ih =>
    rw [walk_add]
    change (S.walk j).step.vectors.Sublist _
    rw [step]
    split
    · exact (vectors_after _ _).trans ih
    exact ih

end Stage
end PlaneScan
end GI.LogSquared.Coordinates.Native
end
