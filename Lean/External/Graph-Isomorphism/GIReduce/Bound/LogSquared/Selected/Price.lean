module

public import GIReduce.Bound.LogSquared.Selected.Charts
public import GIReduce.Bound.LogSquared.Hierarchy.Pending

@[expose] public section

/-!
# The chart decoder fits the same late work exponent without changing the call count
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Selected
open GI.Bound GI.Tasks GI.Faithful GI.Faithful.Linked GI.Faithful.Ordinary
  GI.Faithful.Ordinary.Frame
open Focused
universe v z

open Track
variable {d w e a b p fee : ℕ} {j : Internal d} (r : Tables.Rates)

theorem work_price (hf : fee ≤ Cost.workFee j p) (a : ℕ) :
    cost (Early.degree j e) fee (Cost.workFee j p) ≤
      Cost.workFee j (Joined.rate e a p * 16) := by
  obtain ⟨h₁,h₂,_⟩ := Early.cover j e (Cost.rate e a p)
  have h₃ := Early.below j (Joined.rate e a p)
  have ht : Cost.rate e a p ≤ Joined.rate e a p :=
    (le_max_right _ _).trans (le_max_right _ _)
  have hp : p ≤ Joined.rate e a p :=
    ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _)).trans ht
  have hw : Cost.workFee j p ≤ Cost.workFee j (Joined.rate e a p) := Cost.embed hp hp
  have hn := h₁.trans h₃
  have h := Early.effort hn (h₂.trans h₃) (hf.trans hw) hw
  exact (GI.Tables.Size.up hn (GI.Tables.Size.plus hn h (GI.Tables.Size.one (hf.trans hw)))
    (by decide : max 13 1 + 1 ≤ 16)).trans (LogSquaredBudget.power le_rfl 16)

theorem room_price (hf : fee ≤ Cost.workFee j b) (a : ℕ) :
    cost (Early.degree j e) fee (Cost.workFee j (Hierarchy.exponent r w b)) ≤
      Cost.workFee j (Hierarchy.comparisonWork r e w a b) := by
  have hm : b ≤ Hierarchy.exponent r w b :=
    (le_max_right _ _).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  exact (work_price (e := e) (hf.trans (Cost.embed hm hm)) a).trans
    (Cost.embed (le_max_right _ _) (le_max_right _ _))

theorem call_price :
    Route.count (Early.degree j e) (Early.degree j e) (Cost.limit j (Hierarchy.exponent r w 0)) ≤
      Cost.limit j (Hierarchy.comparisonCalls r e w) :=
  (Early.call_price le_rfl).trans
    (Joined.more (Nat.mul_le_mul_left _ (by decide : 8 ≤ 10)))

end GI.LogSquared.Wide.Selected
end
