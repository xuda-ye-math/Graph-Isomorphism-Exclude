module

public import GIReduce.LogSquared.Positions.TreePassiveRoundLift
public import GIReduce.LogSquared.Positions.TreePassiveRoundPeriod

@[expose] public section

/-!
# Control the center through the scalar kernel of the matrix model
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Passive
open GI.FiniteAlgebra GI.FiniteAlgebra.Transport Module
open GI.LogSquared.Models Function Subgroup Discrepancy
variable {T : Type} [Group T] {p w : ℕ}
variable (D : Paired T p w)

open GI.LogSquared.Classical.Twist.Data

theorem Paired.scalars :
    Nat.card D.model.cover.project.ker ≤ Nat.card D.model.field := by
  let M := D.model.cover
  choose c hc using fun g : M.project.ker => M.scalar g.val g.property
  apply Nat.card_le_card_of_injective c
  intro a b he
  exact Subtype.ext (M.faithful (Units.ext ((hc a).symm.trans
    ((congrArg (Matrix.scalar M.I) he).trans (hc b)))))

variable [Group.IsPerfect D.H]

theorem Paired.split_kernel (h : CentralSections.{0} D.model.cover.G) :
    Nat.card D.q.ker ≤ Nat.card D.model.field := by
  obtain ⟨s,hs⟩ := h D.second D.second_onto D.central_second
  let π := D.first.comp s
  have hp (x : D.model.cover.G) : D.q (π x) = D.model.cover.project x := by
    change D.simple (s x) = _
    rw [D.agree,hs]
  have hu := cover_surjects D.q D.central π (by
    intro t
    obtain ⟨g,hg⟩ := D.model.cover.onto t
    exact ⟨g,(hp g).trans hg⟩)
  let _ := D.secondTable
  let f := fun g : D.model.cover.project.ker => (⟨π g.val,
    MonoidHom.mem_ker.mpr ((hp _).trans (MonoidHom.mem_ker.mp g.property))⟩ : D.q.ker)
  refine (Nat.card_le_card_of_surjective f ?_).trans D.scalars
  intro x
  obtain ⟨g,hg⟩ := hu x.val
  exact ⟨⟨g,MonoidHom.mem_ker.mpr (by rw [← hp,hg]; exact x.property)⟩,Subtype.ext hg⟩

theorem Paired.split_bound (h : CentralSections.{0} D.model.cover.G) : D.KernelBound 1 := by
  have hn := D.model.sizes.dimension
  refine (D.split_kernel h).trans ?_
  exact Nat.le_self_pow (by omega) _

end Passive

end Mixed
end GI.LogSquared.Positions
end

