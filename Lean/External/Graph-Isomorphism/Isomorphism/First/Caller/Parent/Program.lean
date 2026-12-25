module

public import Isomorphism.First.Caller.Parent.Exact

@[expose] public section

/-!
# A verified parent header program

A single program and price work uniformly for all groups, row counts
and labelings. Only the shift of scratch registers depends on the size
of the caller's reserve. The lower grid is copied literally, including
all optional cells and repeated generators.
-/

noncomputable section

namespace GI.Graph.FirstPlans.Frame.Layers

open GI.RAM GI.RAM.First.Parent GI.Tables GI.Faithful

theorem parent_program :
    ∃ (P : ℕ → Program) (A b : ℕ), ∀ k {G : Type} [Group G] {n m d s : ℕ}
        {ρ : RightAction G (Fin n)} {σ : RightAction G (Fin m)}
        (R : Numbered d s G) (p : Layer ρ σ) (c : Cells G n) (u : State), First.high k u →
      RunsTo (P k) (u.set 0 (source R p c)) (u.set 0 (context R p c))
        (A * ((source R p c).length+1)^b) := by
  obtain ⟨P,A,b,run⟩ := Data.program_exists
  refine ⟨P,A,b,?_⟩
  intro k G _ n m d s ρ σ R p c u hi
  have h := run k (parentData R p c) u hi
  rw [parent_output,parent_input] at h
  exact h

def parent : Parent := Classical.choice (by
  obtain ⟨P,A,b,run⟩ := parent_program
  refine ⟨P,fun _ => A,b,?_⟩
  intro k G _ n m d s ρ σ R p c u _ hi
  exact (run k R p c u hi).mono
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ _) _)))

end GI.Graph.FirstPlans.Frame.Layers
