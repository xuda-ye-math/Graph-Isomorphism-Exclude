module

public import GIReduce.Bound.LogSquared.CoreSearch.Trace
public import GIReduce.Bound.LogSquared.TerminalEntry.TableSize

@[expose] public section

/-!
# A uniform budget for the full cyclic-or-split trace
-/

set_option autoImplicit false
namespace GI.LogSquared.Wide.CoreSearch
noncomputable section
open GI.Vector.Homogeneous GI.Vector.Homogeneous.Split GI.Tables GI.Tables.Fixed GI.Bound
open GI.FiniteAlgebra GI.FiniteAlgebra.PermutationProgram
open GI.FiniteAlgebra.Dispatch.Cost.Power
variable {d m n W fee : ℕ}

open GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open Track Track.Cost
variable {e b : ℕ} {j : Internal d} {R : Frame j}
set_option exponentiation.threshold 32768

def base (e b : ℕ) := max (Track.Child.sizePower e * 10 * 39) (max orbitPower b)

def rate (e b : ℕ) := base e b * 26719

theorem reached_size (j : Internal d) (e b : ℕ) :
    VectorEntry.size j e ≤ workFee j (base e b) :=
  (LogSquaredBudget.power (LogSquaredBudget.power (extent_paid j e) 10) 39).trans
    (Cost.embed (le_max_left _ _) (le_max_left _ _))

theorem classified_size (j : Internal d) (e b : ℕ) :
    (Scales.mk d).P ^ orbitPower ≤ workFee j (base e b) := by
  have h : orbitPower ≤ base e b := (le_max_left _ _).trans (le_max_right _ _)
  rw [workFee,LogSquaredBudget.scale]
  exact (Nat.pow_le_pow_right (Scales.mk d).P_pos h).trans
    (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega)))

variable {p u w v : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {N : GI.Vector.Affine.Frame.{0,0} p P d} (A : Relative N u w v)

theorem price (hn : N.Bounds (VectorEntry.size j e)) (hr : A.roots.length ≤ (VectorEntry.size j e)^12)
    (hf : fee ≤ workFee j b) :
    (choose A fee).2 ≤ workFee j (rate e b) := by
  have hs := reached_size j e b
  have hb : b ≤ base e b := (le_max_right _ _).trans (le_max_right _ _)
  exact (choice_cost A (Terminal.Radical.widen hn hs) ((TerminalEntry.size_degree j e).trans hs)
    (classified_size j e b) (hf.trans (Cost.embed hb hb)) (hr.trans (Nat.pow_le_pow_left hs _))).trans
    (LogSquaredBudget.power le_rfl 26719)

end
end GI.LogSquared.Wide.CoreSearch
