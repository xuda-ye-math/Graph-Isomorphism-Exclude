module

public import GIMachine.First.Wreath.Greedy.Program
public import Isomorphism.First.Caller.Wreath.Short

@[expose] public section

/-!
# A concrete first-fit matching program for the aligned grid
-/

namespace GI.Graph.FirstPlans.Frame.Layers.Match

open GI.Tables GI.RAM GI.RAM.First.Blocks.Greedy

variable {G : Type} [Group G] {d s n m : ℕ}
    {ρ : RightAction G (Fin n)} {σ : RightAction G (Fin m)}

theorem output (R : Faithful.Numbered d s G) (p : Layer ρ σ) (a : Fin m)
    (c : Cells G n) (u : G) :
    let v := First.Blocks.Greedy.source (First.Blocks.raw R p a c u)
    reply v v.result = matchedWord R p a c u := by
  dsimp only
  rw [result_eq,matchedWord]
  split <;> rename_i e <;>
    exact congrArg (reply (First.Blocks.Greedy.source (First.Blocks.raw R p a c u))) e

noncomputable def build (deg : ℕ) : Layers.Match deg := by
  let h := compile deg
  refine ⟨h.choose,h.choose_spec.choose,h.choose_spec.choose_spec.choose,?_⟩
  intro G inst d s n m ρ σ R p a c u x hs
  have run := h.choose_spec.choose_spec.choose_spec x (First.Blocks.Greedy.source (First.Blocks.raw R p a c u)) hs
  rw [output] at run
  exact run

theorem available (deg : ℕ) : Nonempty (Layers.Match deg) := ⟨build deg⟩

end GI.Graph.FirstPlans.Frame.Layers.Match
