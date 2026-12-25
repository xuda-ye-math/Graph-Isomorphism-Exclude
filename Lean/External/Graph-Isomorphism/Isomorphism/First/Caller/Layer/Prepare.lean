module

public import Isomorphism.First.Caller.Layer.Choice

@[expose] public section

/-!
# Computing a complete layer context from a numbered matrix

The parent map is determined by the row action. The original packet
remains available as the final suffix of the context.
-/

namespace GI.Graph.FirstPlans.Frame.Layers

open GI.RAM GI.Tables GI.Faithful

structure Prepare where
  program : ℕ → Program
  A : ℕ → ℕ
  b : ℕ
  run : ∀ k {G : Type} [Group G] {n d s : ℕ}
      (R : Numbered d s G) (ρ : RightAction G (Fin n)) (c : Cells G n)
      (hn : 2 ≤ n) (u : State),
    First.low u → First.high k u →
    RunsTo (program k) (u.set 0 (packet R ρ c).encode)
      (u.set 0 (context R (Least.layer ρ R.gens R.generated hn) c))
      (A k * ((packet R ρ c).encode.length+2)^b)

end GI.Graph.FirstPlans.Frame.Layers
