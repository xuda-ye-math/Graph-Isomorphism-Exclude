module

public import Isomorphism.SingleExponential.Auxiliary.Layers.Read

@[expose] public section

/-!
# Realizing the complete scan before sending a recursive request

The loop computes only the first failing index. A final local test
then realizes either a strict restart or one instruction. When every
level passes the original translate itself is the answer.
-/

noncomputable section
set_option autoImplicit false
namespace GI.RAM.Auxiliary.SingleExponential.Double.Site.Prepared

open Formula First First.Image First.Quartic.Inflation Affine.Mixed
open GI.Auxiliary.SingleExponential.Layers GI.Auxiliary.SingleExponential.Forest
open GI.Auxiliary.SingleExponential.Recursion GI.Auxiliary.Common.Regular
open scoped GI.RAM.Auxiliary.SingleExponential.Double.Job
attribute [local instance] GI.Auxiliary.Projection.Common.finite

namespace Tests

variable {α β : Type} {Γ : Context α} {Δ : Context β} {c : ℕ}
    {f : Components.entries.Steps c} {w : α → Site} {d : ∀ i, Displayed (w i).x}
    {t : ∀ i, (w i).Prepared} {r : ∀ i, (t i).Ready}
variable (a : Tests c) (run : a.Renders)
include run

theorem last (data : AtRecord f Γ w d t r) :
    Num Γ (fun i => (a.chain (d i) (t i) (r i)).last.val) := by
  refine Layers.counter (fun i => a.chain (d i) (t i) (r i))
    (data.visible.rank.add (Num.const Γ 1)) ?_
  intro β Δ e inc z number live
  exact (a.read run (data.weaken inc) number live (fun i => (z i).property.2)).progress

theorem dispatch (data : AtRecord f Γ w d t r) :
    Dispatch f Γ w t (fun i => a.process (w i) (d i) (t i)) r := by
  let s i := a.chain (d i) (t i) (r i)
  let failed i := (s i).last.val < (t i).initialRank+1
  have index := a.last run data
  apply Dispatch.branch failed (Layers.less index (data.visible.rank.add (Num.const Γ 1)))
  · let e := @Subtype.val α failed
    have test := a.read run (data.reindex e) (index.reindex e) (fun i => i.property)
      (fun i => (s (e i)).last.property.2)
    exact test.exit _ fun i => a.no (d i.val) (r i.val) i.property
  · let e := @Subtype.val α (fun i => ¬ failed i)
    have endAt i : (s (e i)).last.val = (t (e i)).initialRank+1 :=
      le_antisymm (s (e i)).last.property.1 (Nat.le_of_not_lt i.property)
    exact Dispatch.full (data.input.reindex e) (data.packet.reindex e)
      (fun i => (endAt i) ▸ (s (e i)).last.property.2)
      (fun i => a.yes (d (e i)) (r (e i)) (endAt i))

theorem renders : a.process.Renders := by
  intro α Γ w d f t v hit visible r packet
  exact a.dispatch run ⟨v,hit,visible,packet⟩

theorem physical : Physical a.process.solver := a.process.physical (a.renders run)

end Tests
end GI.RAM.Auxiliary.SingleExponential.Double.Site.Prepared
