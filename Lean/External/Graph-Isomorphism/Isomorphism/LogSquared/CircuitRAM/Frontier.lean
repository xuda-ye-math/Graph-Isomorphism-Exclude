module

public import Isomorphism.LogSquared.CircuitRAM.Trace

@[expose] public section

/-! # A straight-line trace for breadth-first orbit representatives -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 480000
set_option maxRecDepth 4500

namespace GI.LogSquared.StraightLine

open GI.Sift
open scoped _root_.Classical

variable {G X : Type} [Group G] (ρ : RightAction G X) [DecidableEq X] [Fintype X]
    {A : Set G}

def Available (A : Set G) (s : List G) := ∀ g ∈ s, g ∈ A

variable {s : List G}

section
omit [Group G] [DecidableEq X] [Fintype X]

theorem Available.mono {B : Set G} (h : Available A s) (e : A ⊆ B) :
    Available B s := fun g hg => e (h g hg)

theorem Available.suffix (A : Set G) (s : List G) : Available (stock A s) s :=
  fun _ h => fresh h

theorem Available.left {t : List G} (h : Available A (s ++ t)) : Available A s :=
  fun _ p => h _ (List.mem_append_left _ p)

theorem Available.right {t : List G} (h : Available A (s ++ t)) : Available A t :=
  fun _ p => h _ (List.mem_append_right _ p)

end

omit [Fintype X] in
theorem subset (x : X) (h : Available A s) : Available A (fixing ρ x s) :=
  fun _ p => h _ (List.mem_filter.mp p).1

theorem letters_trace (one : (1 : G) ∈ A) (h : Available A s) : Trace A (letters s) := by
  apply Trace.each
  intro x hx
  rcases List.mem_append.mp hx with p | p
  · exact Gate.copy one (h _ p)
  · obtain ⟨g,hg,rfl⟩ := List.mem_map.mp p
    exact ⟨1,one,1,one,g,h _ hg,by simp⟩

def frontier (x : X) (s : List G) (n : ℕ) :=
  (List.range (n+1)).flatMap (stages ρ x s)

omit [Fintype X] in
theorem latest (x : X) (s : List G) (n : ℕ) {g : G} (h : g ∈ stages ρ x s n) :
    g ∈ frontier ρ x s n :=
  List.mem_flatMap.mpr ⟨n,List.mem_range.mpr (Nat.lt_succ_self n),h⟩

omit [Fintype X] in
theorem frontier_trace (x : X) (one : (1 : G) ∈ A) (h : Available A (letters s))
    (n : ℕ) : Trace A (frontier ρ x s n) := by
  induction n with
  | zero =>
    simp only [frontier,List.range_succ,List.range_zero,List.nil_append,List.flatMap_cons,
      List.flatMap_nil,List.append_nil,stages]
    exact Trace.single (Gate.copy one one)
  | succ n ih =>
    have eq : frontier ρ x s (n+1) = frontier ρ x s n ++ stages ρ x s (n+1) := by
      unfold frontier
      rw [List.range_succ,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,
        List.append_nil]
    rw [eq]
    apply ih.append
    apply Trace.each
    intro y hy
    rw [stages] at hy
    rcases List.mem_append.mp ((prune_sublist ρ x _).subset hy) with p | p
    · exact Gate.copy (old one) (fresh (latest ρ x s n p))
    · obtain ⟨g,hg,hg'⟩ := List.mem_flatMap.mp p
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hg'
      exact Gate.mul (old one) (fresh (latest ρ x s n hg)) (old (h _ ha))

end GI.LogSquared.StraightLine
end
