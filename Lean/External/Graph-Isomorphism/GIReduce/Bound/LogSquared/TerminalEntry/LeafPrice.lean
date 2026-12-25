module

public import GIReduce.Bound.LogSquared.TerminalEntry.Simple
public import GIReduce.Bound.LogSquared.Equations.Bound

@[expose] public section

/-!
# Paying for the affine leaves in the original request scale
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.TerminalEntry
open GI.Bound GI.Tasks GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.Vector.Homogeneous GI.FiniteAlgebra.Transport
open Track GI.Faithful.Ordinary.Frame.Mixed
open GI.Vector.Homogeneous.Relative GI.Faithful.Ordinary.Frame.Quartic.Threshold
variable {d e p u w v l t work calls : ℕ} {j : Internal d} {R : Frame j} {c : Rules}
    [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {N : GI.Vector.Affine.Frame.{0,0} p P d}
    {A : Relative N u w v} {C : Split.Cyclic A.top.ker d u} (S : A.LiftList C)
open Focused

open GI.Tables Terminal Track.Cost Equations
variable {r : Rates} {fee b m : ℕ} (hl : widthPower e ≤ l)

theorem width_limit (j : Internal d) (hl : widthPower e ≤ l) (m t : ℕ) :
    2 ≤ limit j (ceiling l m t) ∧ width (VectorEntry.size j e) ≤ limit j (ceiling l m t) := by
  obtain ⟨h₁,h₂⟩ := Hierarchy.base j l (max m t)
  exact ⟨(by decide : 2 ≤ 4).trans h₁,(Nat.le_self_pow (by decide : 14 ≠ 0) _).trans
    ((width_fit hl).trans h₂)⟩

omit [DecidableEq P] in
include hl in
theorem leaf_work (hn : N.Bounds (VectorEntry.size j e)) (hf : fee ≤ workFee j b) :
    fee + (scanBound (Fintype.card P) + total (width (VectorEntry.size j e)) (Cost.workFee j m)
      (Cost.workFee j (Hierarchy.exponent r l b)) fee) ≤ Cost.workFee j (topWork r l b m) := by
  let a := Hierarchy.exponent r l b
  have hb : b ≤ a := (le_max_right _ _).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  have ht : a ≤ ceiling l m a := (le_max_right _ _).trans (le_max_right _ _)
  have hm : m ≤ ceiling l m a := (le_max_left _ _).trans (le_max_right _ _)
  obtain ⟨h₁,h₂⟩ := width_limit j hl m a
  have h₃ := Early.below j (ceiling l m a)
  exact (work_power (h₁.trans h₃) ((degree_width hn).trans (h₂.trans h₃))
    (h₂.trans h₃) (hf.trans (Cost.embed (hb.trans ht) (hb.trans ht)))
    (Cost.embed hm hm) (Cost.embed ht ht)).trans (LogSquaredBudget.power le_rfl 8)

include hl in
theorem leaf_calls (j : Internal d) (r : Rates) (t : ℕ) :
    count (width (VectorEntry.size j e)) (Cost.limit j t) (Cost.limit j (Hierarchy.exponent r l 0)) ≤
      Cost.limit j (topCalls r l t) := by
  obtain ⟨h₁,h₂⟩ := width_limit j hl t (Hierarchy.exponent r l 0)
  conv_rhs => rw [topCalls,Cost.limit,pow_mul]
  exact calls_power h₁ h₂ (at_limit j ((le_max_left _ _).trans (le_max_right _ _)))
    (at_limit j ((le_max_right _ _).trans (le_max_right _ _)))

end GI.LogSquared.Wide.TerminalEntry
end
