module

public import Isomorphism.LogSquared.CircuitRAM.Trials

@[expose] public section

/-! # A uniform trace for all strong-generator insertions -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 480000
set_option maxRecDepth 4500

namespace GI.LogSquared.StraightLine

open GI.Sift
open scoped _root_.Classical

variable {G X : Type} [Group G] (ρ : RightAction G X) [DecidableEq X] [Fintype X]
    {A : Set G}

def history (xs : List X) (s : List G) (k : ℕ) :=
  (List.range k).flatMap fun i => epoch ρ xs (rebuild ρ xs i s)

theorem rebuild_more (xs : List X) (s : List G) (k : ℕ) :
    rebuild ρ xs (k+1) s = (repair ρ xs (rebuild ρ xs k s)).toList ++ rebuild ρ xs k s := by
  induction k generalizing s with
  | zero =>
    rw [rebuild,rebuild]
    cases repair ρ xs s <;> rfl
  | succ k ih =>
    rw [rebuild,rebuild]
    cases e : repair ρ xs s with
    | none => simp [e]
    | some g => exact ih (g :: s)

theorem history_trace (xs : List X) (s : List G) (one : (1 : G) ∈ A)
    (h : Available A s) (k : ℕ) :
    Trace A (history ρ xs s k) ∧ Available (stock A (history ρ xs s k)) (rebuild ρ xs k s) := by
  induction k with
  | zero => exact ⟨Trace.nil,h.mono old⟩
  | succ k ih =>
    have eq : history ρ xs s (k+1) = history ρ xs s k ++ epoch ρ xs (rebuild ρ xs k s) := by
      unfold history
      rw [List.range_succ,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,
        List.append_nil]
    rw [eq,stock_append,rebuild_more]
    exact ⟨ih.1.append (epoch_trace ρ xs (old one) ih.2),extend_epoch ρ ih.2⟩

def preparation (xs : List X) (s : List G) :=
  history ρ xs s (xs.length * Fintype.card X + 1) ++ rows ρ xs (strongList ρ xs s)

def tape (xs : List X) (s : List G) (g : G) :=
  preparation ρ xs s ++ (walk ρ xs (strongList ρ xs s) g).reverse

theorem tape_trace (xs : List X) (s : List G) (hb : IsBase ρ xs (listGroup s))
    (g : G) (hg : g ∈ listGroup s) :
    Trace (stock {1} s) (tape ρ xs s g) ∧ g ∈ tape ρ xs s g := by
  have one : (1 : G) ∈ stock {1} s := old rfl
  obtain ⟨good,gen⟩ := history_trace ρ xs s one (Available.suffix _ _)
    (xs.length * Fintype.card X + 1)
  have pre : Trace (stock {1} s) (preparation ρ xs s) := good.append (rows_trace ρ xs (old one) gen)
  have ready : Available (stock (stock {1} s) (preparation ρ xs s)) (rows ρ xs (strongList ρ xs s)) :=
    (Available.suffix _ (history ρ xs s _ ++ rows ρ xs (strongList ρ xs s))).right
  have last := ((strongList_correct ρ hb).2.2.sift_iff g).mpr hg
  exact ⟨pre.append (backward ρ ready (old one) last),
    List.mem_append_right _ (List.mem_reverse.mpr (begins _ _ _ _))⟩

end GI.LogSquared.StraightLine
end
