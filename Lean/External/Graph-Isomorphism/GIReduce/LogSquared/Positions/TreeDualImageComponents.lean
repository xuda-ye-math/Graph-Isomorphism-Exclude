module

public import GIReduce.LogSquared.Positions.TreeDualImageArray

@[expose] public section

/-!
# Sum the charges of successive block tests without losing subgroup correlations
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
open Module GI.FiniteAlgebra GI.FiniteAlgebra.Transport GI.Service
open GI.LogSquared.Classical.Natural
variable {K L B : Type} [Group K] [Group L] [Group B] (f : K →* L)
    (δ : K →* B) {p M : ℕ} [Fact p.Prime] (lay : ImageLayer f δ p M)
    {Q : Type} {R : Q → Type} {fee : Q → ℕ}
    {P : Type} [Fintype P] [DecidableEq P] [DecidableEq K] (D : Domain K P)
    [Finite K] (send : Packets p f R fee) (leaf : Cut.AffineBase (ZMod p) K R fee)
    {G : Type} [Group G] [Finite G] (j : G →* K) (hj : Function.Injective j)
open Cut Blocks.Sections

include lay hj in
def componentImage (b : Cut.Component p G) :
    Cut.LocalTest R fee (componentSet b) (M^3 * componentSize b) := by
  letI := charP_of_injective_algebraMap (algebraMap (ZMod p) b.F).injective p
  intro J t
  exact Cut.rename (arrayImage f δ lay D send leaf (j.comp J.subtype)
    (hj.comp J.subtype_injective) (stripRestrict b.A J) (b.u ∘ J.subtype)
    (b.a ∘ J.subtype) (b.d ∘ J.subtype) (raw_restrict b.A b.u b.a b.d b.laws J)
    b.m (rawMove b.A b.u b.a b.d b.n t⁻¹))
    (raw_local b.A b.u b.a b.d b.m b.n b.laws J t)

variable {I : Type} (b : I → Cut.Component p G)

include lay hj in
def compareImages (l : List I) :
    Cut.Plan R fee (componentsSet b l) (M^3 * componentsCost b l) := by
  unfold componentsSet componentsCost
  induction l with
  | nil =>
    have he : Cut.common (fun i => componentSet (b i)) [] = Set.univ :=
      Set.eq_univ_of_forall fun _ _ h => (List.not_mem_nil h).elim
    rw [he]
    exact ⟨.done (allLabels (shortSeeds G)),fun _ => Nat.zero_le _⟩
  | cons i l ih =>
    rw [List.map_cons,List.sum_cons,Nat.add_comm,mul_add]
    refine Cut.sequence (common_tail i _ l) ih ?_
    intro c hc
    exact Cut.finish (Cut.rename (componentImage f δ lay D send leaf j hj (b i)
      (Tail.group c) c.rep) (common_local i _ l c hc))
      (returnInside c ((common_tail i _ l).trans hc.ge))

end DualAxis
end Passive

end Mixed
end GI.LogSquared.Positions
end

