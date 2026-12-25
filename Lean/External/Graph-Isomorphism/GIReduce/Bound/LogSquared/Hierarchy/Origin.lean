module

public import GIReduce.Bound.LogSquared.Focused.Install
public import GIReduce.Bound.LogSquared.Hierarchy.Power

@[expose] public section

/-!
# Installing the table algorithm at the original input scale
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Hierarchy
open GI.Bound GI.Faithful GI.Faithful.Ordinary GI.Tables
open GI.Faithful.Ordinary.Table.Local
variable {d w u N t s : ℕ} {j : Internal d} {c : Rules} {F : Frame j}
    {G : Type} [Group G] {R : Numbered d s G} (S : Split R)
open GI.Tables.Fixed GI.Vector.Homogeneous.Terminal GI.LogSquared.Wide.Series
variable {H : Type} [Group H] {n k : ℕ} {τ : RightAction H (Fin k)}
    (D : Scope R H) (ρ : RightAction H (Fin n))

variable {S} (h : Labels.Margin S F c w u N) (fee : ℕ) (f : Inputs F c w u)

open GI.ChiefStep
variable (main : GI.CFSG) (he : max GI.LogSquared.Models.orderPower 32 ≤ w+1)
    (r : Rates) (hd : 5 ≤ d)

open Track

def exponent (r : Rates) (w b : ℕ) := max (w+2) b * totalPower r

theorem base (j : Internal d) (w b : ℕ) :
    4 ≤ Cost.limit j (max (w+2) b) ∧ Origin.size j w w ≤ Cost.limit j (max (w+2) b) := by
  have hx := j.min_measure
  have hn := (Origin.lower w w j).1
  have h : Origin.size j w w ≤ Cost.limit j (max (w+2) b) := by
    rw [Origin.size,Cost.limit,← mul_pow]
    exact Nat.pow_le_pow_right (Nat.mul_pos (by omega) (by omega)) (le_max_left _ _)
  exact ⟨(by decide : 4 ≤ 16).trans (hx.trans (hn.trans h)),h⟩

variable {b : ℕ} (hf : fee ≤ Cost.workFee j b)

include hf in
theorem priced (w : ℕ) :
    price .work r (Origin.size j w w) fee ≤ Cost.workFee j (exponent r w b) ∧
    price .calls r (Origin.size j w w) fee ≤ Cost.limit j (exponent r w 0) := by
  obtain ⟨ha,hn⟩ := base j w b
  obtain ⟨ha',hn'⟩ := base j w 0
  have hl := Focused.Early.below j (max (w+2) b)
  have hx := hf.trans (Cost.embed (le_max_right (w+2) b) (le_max_right _ _))
  refine ⟨(powers fee r (ha.trans hl) (hn.trans hl) hx).1.trans
    (LogSquaredBudget.power le_rfl (totalPower r)),?_⟩
  rw [exponent,Cost.limit,pow_mul]
  exact requests fee r ha' hn'

include main he hd hf in
def atOrigin : Focused.TablesAt F c w u (Origin.size j w w)
    (Cost.workFee j (exponent r w b)) (Cost.limit j (exponent r w 0)) :=
  install fee main he r hd (priced fee r hf w).1 (priced fee r hf w).2


end GI.LogSquared.Wide.Hierarchy
end
