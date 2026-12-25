module

public import Isomorphism.LogSquared.CircuitRAM.Frontier

@[expose] public section

/-! # Orbit and Schreier rows at every stabilizer level -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 480000
set_option maxRecDepth 4500

namespace GI.LogSquared.StraightLine

open GI.Sift
open scoped _root_.Classical

variable {G X : Type} [Group G] (ρ : RightAction G X) [DecidableEq X] [Fintype X]
    {A : Set G}

def row (x : X) (s : List G) :=
  (letters s ++ frontier ρ x s (Fintype.card X)) ++ stabilizerList ρ x s

def rows : List X → List G → List G
  | [], _ => []
  | x :: xs, s => row ρ x s ++ rows xs (fixing ρ x s)

variable {s : List G} {x : X} {xs : List X}

theorem row_trace (x : X) (one : (1 : G) ∈ A) (h : Available A s) :
    Trace A (row ρ x s) := by
  have front := frontier_trace ρ x (old one) (Available.suffix A (letters s)) (Fintype.card X)
  apply ((letters_trace one h).append front).append
  apply Trace.each
  intro z hz
  obtain ⟨r,hr,t⟩ := List.mem_flatMap.mp (show z ∈ schreierList ρ x s (orbitReps ρ x s)
    from hz)
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp t
  let R := orbitReps ρ x s
  have p : ∀ g ∈ R, g ∈ stock A (letters s ++ frontier ρ x s (Fintype.card X)) :=
    fun g hg => fresh (List.mem_append_right _ (latest ρ x s _ hg))
  exact ⟨r,p r hr,a,fresh (List.mem_append_left _ ha),_,
    p _ (representative_mem ρ x (orbitReps_one ρ x s) (r*a)),rfl⟩

theorem rows_trace (xs : List X) (one : (1 : G) ∈ A) (h : Available A s) :
    Trace A (rows ρ xs s) := by
  induction xs generalizing s with
  | nil => exact Trace.nil
  | cons x xs ih => exact (row_trace ρ x one h).both (ih (subset ρ x h))

theorem material (h : Available A (rows ρ (x :: xs) s)) :
    Available A (orbitReps ρ x s) ∧ Available A (stabilizerList ρ x s) ∧
      Available A (rows ρ xs (fixing ρ x s)) := by
  rw [rows,row] at h
  exact ⟨fun g hg => h.left.left.right _ (latest ρ x s _ hg),h.left.right,h.right⟩

end GI.LogSquared.StraightLine
end
