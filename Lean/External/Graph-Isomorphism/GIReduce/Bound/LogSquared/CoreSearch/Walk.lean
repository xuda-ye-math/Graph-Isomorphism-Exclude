module

public import GIReduce.Bound.LogSquared.CoreSearch.Prepare

@[expose] public section

/-!
# Charging only the reached rounds of the class-two search
-/

set_option autoImplicit false
namespace GI.LogSquared.Wide.CoreSearch
noncomputable section
open GI.Vector.Homogeneous GI.Vector.Homogeneous.Split GI.Tables GI.Tables.Fixed GI.Bound
open GI.FiniteAlgebra GI.FiniteAlgebra.PermutationProgram
open GI.FiniteAlgebra.Dispatch.Cost.Power
variable {d m n W fee : ℕ}

open GI.Vector.Homogeneous.Terminal
set_option exponentiation.threshold 32768
variable {p u w v : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : GI.Vector.Affine.Frame.{0,0} p P d} {A : Relative N u w v}
    (hn : N.Bounds W) (hd : d ≤ W) (hP : (Scales.mk d).P ^ orbitPower ≤ W) (hf : fee ≤ W)

open GI.Quartic GI.Vector.Homogeneous.Relative
variable [DecidableEq P] (s : A.CoreSearch)

def finish (fee : ℕ) :=
  match ht : (A.candidateOf (innerCenter s.E) s.stage.center_normal s.base.gens s.base.image).scan with
  | some _ => 0
  | none =>
    let h := (A.candidateOf_none _ s.stage.center_normal _ s.base.image).mp ht
    prepare A s.base.gens (s.central h).gens fee

def cycle (fee : ℕ) := A.scanCost s.base.gens + (growth A fee + finish s fee)

def follow (fee : ℕ) : (m : ℕ) → (s : A.CoreSearch) → Nat.log 2 s.E.index < m → ℕ
  | 0,_,h => False.elim (Nat.not_lt_zero _ h)
  | m+1,s,h =>
    cycle s fee +
      match s.round with
      | .inl _ => 0
      | .inr v => follow fee m v.val (lt_of_lt_of_le v.property (Nat.le_of_lt_succ h))

include hn hd hP hf

theorem finish_cost : finish s fee ≤ W^565 := by
  unfold finish
  split
  · exact Nat.zero_le _
  exact prepare_cost A hn hd hP hf _ _ s.base.short (CoreRows.short _)

theorem cycle_cost (hr : A.roots.length ≤ W^12) : cycle s fee ≤ W^567 := by
  have h₂ := (by decide : 2 ≤ 16).trans hn.large
  exact Size.plus h₂ (scan_cost A hn hd _ s.base.short)
    (Size.plus h₂ (growth_cost A hn hP hf hr) (finish_cost hn hd hP hf s))

theorem follow_cost (hr : A.roots.length ≤ W^12) (m : ℕ) (h : Nat.log 2 s.E.index < m) :
    follow fee m s h ≤ m * W^567 := by
  induction m generalizing s with
  | zero => exact (Nat.not_lt_zero _ h).elim
  | succ m ih =>
    rw [follow,Nat.succ_mul,Nat.add_comm (m * _)]
    apply Nat.add_le_add (cycle_cost hn hd hP hf s hr)
    split
    · exact Nat.zero_le _
    exact ih _ _

end
end GI.LogSquared.Wide.CoreSearch
