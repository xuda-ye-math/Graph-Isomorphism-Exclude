module

public import GIReduce.LogSquared.Positions.TreePassiveContraction

@[expose] public section

/-!
# Check the passive threshold on any one composition chain
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Passive
open GI.Vector.Source Subgroup Function
variable {G Q : Type} [Group G] [Group Q] {b : ℕ}

theorem Small.chain [hfin : Finite G] (c : CompositionChain G) :
    Small b G ↔ c.All (fun S _ => ¬ IsMulCommutative S → Nat.card S ≤ 2^b) := by
  revert hfin
  induction c with
  | trivial G =>
    intro _
    exact ⟨fun _ => True.intro,fun _ => Small.of_solvable⟩
  | @step G _ N _ _ _ ih =>
    intro _
    change Small b G ↔ (¬ IsMulCommutative (G ⧸ N) → Nat.card (G ⧸ N) ≤ 2^b) ∧ _
    constructor
    · intro h
      refine ⟨fun hn => ?_,ih.mp (h.subgroup N)⟩
      have _ := Simple.perfect_of_nonabelian hn
      exact h _ (IsSection.of_surjective _ (QuotientGroup.mk'_surjective N))
    · rintro ⟨hh,hr⟩
      apply Small.extension (QuotientGroup.mk' N)
      · rw [QuotientGroup.ker_mk']
        exact ih.mpr hr
      by_cases hc : IsMulCommutative (G ⧸ N)
      · exact Small.of_solvable
      exact Small.of_order (hh hc)

end Passive

end Mixed
end GI.LogSquared.Positions
end

