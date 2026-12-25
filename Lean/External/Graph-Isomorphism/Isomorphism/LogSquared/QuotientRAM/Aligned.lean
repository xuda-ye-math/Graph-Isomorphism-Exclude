module

public import Isomorphism.LogSquared.QuotientRAM.Projections

@[expose] public section

/-! # Aligned image lifts with the exact denominator suffix -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 4500

namespace GI.LogSquared.QuotientChief
open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Labels
open GI.Faithful GI.Vector.Affine GI.FiniteAlgebra GI.Service
open GI.RAM.First.Quartic.Inflation
open GI.Vector.Affine.Frame.Chief GI.RAM.Quartic
open scoped _root_.Classical

variable {m : ℕ} (c : Cover (Fin m))

namespace Piece

/-- The prefix preserves order and repetitions, so separate one-factor
queries give correlated lifts of the same generators. The suffix generates
precisely the denominator. -/
theorem aligned :
    ∃ (p : RAM.Program) (b : ℕ), ∀ (m : ℕ) (c : Cover (Fin m)) (P : Piece c)
      (i j : P.Index) (s : List P.group),
      (∀ g, P.projection (P.liftPair i j g) = P.keep i j (P.projection g)) ∧
      listGroup P.lowList = P.projection.ker ∧
      RunsIn p (P.pairInput i j s) (P.label (s.map (P.liftPair i j) ++ P.lowList))
        (((P.pairInput i j s).length+2)^b) := by
  obtain ⟨p,b,run⟩ := pair_cost
  exact ⟨p,b,fun m c P i j s =>
    ⟨P.cut i j,P.job.kernel_generated,run ⟨m,c,P,i,j,s⟩⟩⟩

end Piece

end GI.LogSquared.QuotientChief
end
