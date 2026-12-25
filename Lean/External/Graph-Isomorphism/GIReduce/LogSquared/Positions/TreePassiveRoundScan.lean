module

public import GIReduce.LogSquared.Positions.TreePassiveRoundArea

@[expose] public section

/-!
# Apply the enumeration price to the parameters returned by the product change
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Passive
open GI.FiniteAlgebra GI.FiniteAlgebra.Transport Module
open GI.Vector.Source Function GI.Abelian.Heavy RadicalFree Subgroup
variable {p k b : ℕ} [Fact p.Prime] {Y Q I : Type} {z : Limits}
    (v : Instance p Y z) [Group Q] (q : v.q.H →* Q) (hq : Surjective q)
    (P : ∀ M : minima Q, Power M) [Fintype (minima Q)]
    [Fintype I] [DecidableEq I] (ι : I → Index P) (hi : Injective ι)
    [∀ i, DecidableEq (simpleType P (ι i))] {w : I → ℕ}
    (D : ∀ i, Paired (simpleType P (ι i)) p (w i))
    (h : ∀ i, (D i).KernelBound k)

variable [Fintype Y] (main : CFSG) (gap : Gap (named v.P.L v.q.incl) ⊤ z.t)
variable (hs : Small b v.q.H)
open FrameTree

local notation "newBudget" => nextLimits z k b (pairMass P ι D)
local notation "fresh" => nextPanel v q hq P ι hi D h main gap hs

structure Window (z : Limits) (b : ℕ) : Prop where
  positive : 0 < z.r
  threshold : 0 < z.t
  below : z.t^8 ≤ 256*z.r
  sections : b ≤ z.t^14

theorem start_window {r : ℕ} (hr : 0 < r) (e A : ℕ) :
    Window (limitsAt r (eighth r) e A) ((eighth r)^14) :=
  ⟨hr,(eighth_bounds hr).1,(eighth_bounds hr).2,le_rfl⟩

theorem Window.next (H : Window z b) (k A : ℕ) : Window (nextLimits z k b A) b := by
  have h := (radius_bounds H.positive).1
  exact ⟨H.positive.trans_le h,H.threshold,H.below.trans (Nat.mul_le_mul_left _ h),H.sections⟩

omit [DecidableEq I] [∀ i, DecidableEq (simpleType P (ι i))] in
include h hs hq hi main gap in
theorem paired_parameters (H : Window z b) :
    (newBudget).M + 4*z.t*(newBudget).a ≤ scanRate k * (v.P.widthSum + z.r^2) ∧
    pairMass P ι D * ((newBudget).r * (z.t+1)) ≤ areaRate k * z.r^2 * v.P.widthSum := by
  obtain ⟨hL,ht,hb,hb'⟩ := eighth_products H.threshold H.below H.sections
  have ha := order_total v q hq P ι hi D h main gap hs hL
  have he := area_bound H.positive ht ha
  exact ⟨cutoff_bound H.positive hb' hb he,he⟩

end Passive

end Mixed
end GI.LogSquared.Positions
end

