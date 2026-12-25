module

public import Isomorphism.LogSquared.CircuitRAM.Stripping

@[expose] public section

/-! # Covering every residual selected during strong generation -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 480000
set_option maxRecDepth 4500

namespace GI.LogSquared.StraightLine

open GI.Sift
open scoped _root_.Classical

variable {G X : Type} [Group G] (ρ : RightAction G X) [DecidableEq X] [Fintype X]
    {A : Set G}

def trials : List X → List G → List G
  | [], _ => []
  | x :: xs, s =>
    (stabilizerList ρ x s).flatMap (walk ρ xs (fixing ρ x s)) ++ trials xs (fixing ρ x s)

def epoch (xs : List X) (s : List G) := rows ρ xs s ++ trials ρ xs s

variable {s : List G} {xs : List X} {g : G}

theorem trials_trace (one : (1 : G) ∈ A) (h : Available A (rows ρ xs s)) :
    Trace A (trials ρ xs s) := by
  induction xs generalizing s with
  | nil => exact Trace.nil
  | cons x xs ih =>
    obtain ⟨_,p,tail⟩ := material ρ h
    exact (Trace.collect _ _ (fun g hg => forward ρ tail one
      (Gate.copy one (p g hg)))).both (ih tail)

theorem epoch_trace (xs : List X) (one : (1 : G) ∈ A) (h : Available A s) :
    Trace A (epoch ρ xs s) :=
  (rows_trace ρ xs one h).append (trials_trace ρ (old one) (Available.suffix _ _))

theorem found (h : repair ρ xs s = some g) : g ∈ trials ρ xs s := by
  induction xs generalizing s with
  | nil => simp [repair] at h
  | cons x xs ih =>
    rw [trials]
    rw [repair] at h
    cases e : scan ρ xs (fixing ρ x s) (stabilizerList ρ x s) with
    | none =>
      simp only [e] at h
      exact List.mem_append_right _ (ih h)
    | some r =>
      simp only [e] at h
      have eq : r = g := Option.some.inj h
      obtain ⟨a,ha,hit⟩ := List.exists_of_findSome?_eq_some (show
        (stabilizerList ρ x s).findSome? (missing ρ xs (fixing ρ x s)) = some r from e)
      rw [← eq]
      exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨a,ha,missing_mem ρ hit⟩)

theorem extend_epoch (h : Available A s) :
    Available (stock A (epoch ρ xs s)) ((repair ρ xs s).toList ++ s) := by
  intro g hg
  rcases List.mem_append.mp hg with p | p
  · exact fresh (List.mem_append_right _ (found ρ (Option.mem_toList.mp p)))
  · exact old (h g p)

end GI.LogSquared.StraightLine
end
