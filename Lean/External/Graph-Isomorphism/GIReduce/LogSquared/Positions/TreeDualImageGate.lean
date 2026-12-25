module

public import GIReduce.LogSquared.Positions.TreeDualImagePrice

@[expose] public section

/-!
# Enumerate the actual translates by local membership tests
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Passive
namespace DualAxis
open GI.Vector.Source GI.Linear GI.RadicalFree Subgroup
open GI.Abelian.Heavy.Normalizer
open scoped GI.Linear
open Function
variable {I H P : Type} [Group H] [Group P] {r p : ℕ}
    {G L : I → Type} [∀ i, Group (G i)] [∀ i, Group (L i)]
    {J : I → Type} {T : ∀ i, J i → Type} [∀ i j, Group (T i j)]
    (s : ∀ i, Site (G i) (L i) (T i) (sectionBits r)) (f : ∀ i, H →* G i)

variable (q : H →* P)
local notation "U" => axisAt s f
local notation "R" => MonoidHom.ker (gate s f)

open GI.FiniteAlgebra GI.FiniteAlgebra.Transport GI.Service GI.LogSquared.Coordinates Module
variable (test : H → Bool) (spec : ∀ u, test u ↔ ∀ i, f i u ∈ (s i).K)
    (roots : List H) (ht : listGroup roots = ⊤) {cap : ℕ} (bound : (R).index ≤ cap)

include spec in
theorem gate_test (u : H) : test u ↔ u ∈ R :=
  (spec u).trans (gate_iff s f u).symm


variable (K : Subgroup H) (ok : ∀ u, test u ↔ u ∈ K)

include ht in
theorem gate_lists [Finite H] (hc : K.index ≤ cap) :
    RightCosets.Output K (tails K test ok roots cap) (smallGenerators K test ok roots cap) ∧
    (tails K test ok roots cap).length = K.index := by
  have h := RightCosets.output K test ok roots cap ht hc
  exact ⟨h,RightCosets.count K h.distinct h.covers⟩

end DualAxis
end Passive

end Mixed
end GI.LogSquared.Positions
end
