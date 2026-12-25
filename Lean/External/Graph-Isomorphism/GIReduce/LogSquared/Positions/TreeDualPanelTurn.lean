module

public import GIReduce.LogSquared.Positions.TreeDualPanelState

@[expose] public section

/-!
# Start the next level at a gap in the actual frame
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
open FrameTree FrameTree.Levels
variable {p r u W : ℕ} [Fact p.Prime] {O Z Y : Type} [Fintype O] {z : Limits}
    {B : O → PassiveFactor p r} {v : Instance p Y z}


open GI.LogSquared.Models
variable [Fintype Y] [DecidableEq Y] [Fintype Z] (a : FrameData v Z B W u)
    (main : CFSG) (c : CoverFacts) (hr : highThreshold ≤ r)
    (ht : 64 * Named.orderRate ≤ z.t)

local notation "pass" => RightAction.toPerm (perm v.q.incl)
local notation "mark" => named v.P.L v.q.incl
attribute [local instance] Instance.eqGroup Instance.finite_source

include main c hr ht in
theorem FrameData.turn (h : Gap (mark) (pass).ker z.t) :
    Nonempty (Level p r a.width (u / 2) Z v.Output (levelLimit r a.width * v.d)) := by
  let _ : ∀ i, Finite ((mark).E i) := v.P.fields
  let f := label v.q.incl
  have hj : ∀ x, (pass).rangeRestrict x = 1 → (∀ i, f i x = 1) → x = 1 := fun x hx =>
    (labeled v.P.L v.q.incl v.q.injective).detect x (congrArg Subtype.val hx)
  have gap : Gap (mark) (pass).rangeRestrict.ker z.t := by
    rw [MonoidHom.ker_rangeRestrict]
    exact h
  obtain ⟨l⟩ := actual_level f (fun i => (a.atlas.slots i).matrix)
    (pass).rangeRestrict (mark) main c hr (fun i => (a.atlas.slots i).width)
    (fun i => (a.atlas.slots i).central) v.q.task v.q.x v.q.y v.domain a.passive
    (le_refl a.width) a.kernel ht hj gap
  rw [← v.q.size]
  exact ⟨l.returnAs (fun x => v.q.restore x.result) (Nat.div_le_div_right a.score)⟩

end DualAxis
end Passive

end Mixed
end GI.LogSquared.Positions
end

