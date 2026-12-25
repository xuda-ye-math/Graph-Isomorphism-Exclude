module

public import GIReduce.LogSquared.Positions.TreeResidualLift

@[expose] public section

/-!
# One comparison on a supplement suffices for the complete answer
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Batch
open GI.FiniteAlgebra GI.FiniteAlgebra.Transport
variable {G : Type} [Group G] (K J : Subgroup G) [K.Normal] (k : List G)
    (hk : listGroup k = K)

variable (he : K ⊔ J = ⊤) (P : Set G) (hf : ∀ z ∈ K, ∀ g, z*g ∈ P ↔ g ∈ P)
    (r : Stack.Reply (J.subtype ⁻¹' P))

include he hk hf in
theorem adjoin_solutions : answers (adjoin J k r.answer) = P := by
  rw [adjoin_exact K J k hk,r.sound]
  ext g
  constructor
  · rintro ⟨z,hz,j,hj,rfl⟩
    exact (hf z hz j.val).mpr hj
  · intro hg
    have h : g ∈ K ⊔ J := he ▸ Subgroup.mem_top _
    obtain ⟨z,hz,u,hu,rfl⟩ := Subgroup.mem_sup_of_normal_left.mp h
    exact ⟨z,hz,⟨u,hu⟩,(hf z hz u).mp hg,rfl⟩

variable {X : Type} [Fintype X] [DecidableEq X] [DecidableEq G] (D : Service.Domain G X)

include he hk hf in
def adjoinReply : Stack.Reply P := by
  let _ := Finite.of_injective _ D.faithful
  refine ⟨BudgetTest.shorten D.member (adjoin J k r.answer),?_,
    BudgetTest.shorten_limit _ D.member_iff _⟩
  rw [BudgetTest.shorten_exact _ D.member_iff,adjoin_solutions K J k hk he P hf r]

end Batch

end Mixed
end GI.LogSquared.Positions
end

