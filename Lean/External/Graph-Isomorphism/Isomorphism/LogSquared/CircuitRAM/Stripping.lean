module

public import Isomorphism.LogSquared.CircuitRAM.Rows

@[expose] public section

/-! # Forward residuals for repairs and reversed residuals for the queried element -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 480000
set_option maxRecDepth 4500

namespace GI.LogSquared.StraightLine

open GI.Sift
open scoped _root_.Classical

variable {G X : Type} [Group G] (ρ : RightAction G X) [DecidableEq X] [Fintype X]
    {A : Set G}

def walk : List X → List G → G → List G
  | [], _, g => [g]
  | x :: xs, s, g => g :: walk xs (fixing ρ x s) (residual ρ x (orbitReps ρ x s) g)

variable {s : List G} {xs : List X} {g r : G}

theorem begins (xs : List X) (s : List G) (g : G) : g ∈ walk ρ xs s g := by
  cases xs <;> simp [walk]

theorem forward (h : Available A (rows ρ xs s)) (one : (1 : G) ∈ A)
    (hg : Gate A g) : Trace A (walk ρ xs s g) := by
  induction xs generalizing A s g with
  | nil => exact Trace.single hg
  | cons x xs ih =>
    obtain ⟨p,_,tail⟩ := material ρ h
    apply (Trace.single hg).append
    apply ih (tail.mono old) (old one)
    exact Gate.div (old one) (fresh List.mem_cons_self)
      (old (p _ (representative_mem ρ x (orbitReps_one ρ x s) g)))

theorem backward (h : Available A (rows ρ xs s)) (one : (1 : G) ∈ A)
    (hg : sift ρ (tentative ρ xs s) g = 1) :
    Trace A (walk ρ xs s g).reverse := by
  induction xs generalizing s g with
  | nil =>
    change g = 1 at hg
    rw [hg,walk,List.reverse_singleton]
    exact Trace.single (Gate.copy one one)
  | cons x xs ih =>
    obtain ⟨p,_,tail⟩ := material ρ h
    let r := representative ρ x (orbitReps ρ x s) g
    let d := residual ρ x (orbitReps ρ x s) g
    have hr : r ∈ A := p _ (representative_mem ρ x (orbitReps_one ρ x s) g)
    rw [walk,List.reverse_cons]
    apply (ih tail (g := d) hg).append
    apply Trace.single
    have hd : d ∈ (walk ρ xs (fixing ρ x s) d).reverse := List.mem_reverse.mpr (begins _ _ _ _)
    exact ⟨d,fresh hd,r,old hr,1,old one,by simp [d,residual,r]⟩

theorem missing_mem (h : missing ρ xs s g = some r) : r ∈ walk ρ xs s g := by
  induction xs generalizing s g with
  | nil => simp [missing] at h
  | cons x xs ih =>
    rw [walk]
    simp only [missing] at h
    split at h
    · exact List.mem_cons_of_mem _ (ih h)
    · rw [← Option.some.inj h]
      exact List.mem_cons_self

end GI.LogSquared.StraightLine
end
