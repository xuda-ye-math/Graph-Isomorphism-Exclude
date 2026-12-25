module

public import Isomorphism.First.Caller.Align.Exact
public import Isomorphism.First.Caller.Align.Size

@[expose] public section

/-!
# A verified implementation of aligned cell preparation

There is one finite alignment program for every register reserve.
It is uniform in the abstract group, the two actions and the cells.
The input need not satisfy a matching or compactness promise.
-/

noncomputable section

namespace GI.Graph.FirstPlans.Frame.Layers

open GI.RAM GI.Tables GI.RAM.First.Align
open GI.Faithful (Numbered)

theorem align_program :
    ∃ (P : ℕ → Program) (A b : ℕ), ∀ k {G : Type} [Group G] {n m d s : ℕ}
        {ρ : RightAction G (Fin n)} {σ : RightAction G (Fin m)}
        (R : Numbered d s G) (p : Layer ρ σ) (i j : Fin m) (c : Cells G n) (u : State),
      First.high k u →
      RunsTo (P k) (u.set 0 (alignInput R p i j c)) (u.set 0 (alignOutput R p i j c))
        (A * ((alignInput R p i j c).length+1)^b) := by
  obtain ⟨P,A,b,run⟩ := Bundle.program_exists
  refine ⟨P,A,b,?_⟩
  intro k G _ n m d s ρ σ R p i j c u hh
  have h := run k (Align.bundle R p i j c) u hh
  rw [Align.wire_eq,Align.output_wire] at h
  exact h

def align : Align := Classical.choice (by
  obtain ⟨P,A,b,run⟩ := align_program
  refine ⟨P,fun _ => A,b,?_⟩
  intro k G _ n m d s ρ σ R p i j c u _ hh
  exact (run k R p i j c u hh).mono
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ _) _)))

end GI.Graph.FirstPlans.Frame.Layers
