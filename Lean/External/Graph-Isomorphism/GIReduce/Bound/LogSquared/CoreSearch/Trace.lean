module

public import GIReduce.Bound.LogSquared.CoreSearch.Walk

@[expose] public section

/-!
# One branch trace for both the prepared test and its ledger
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

def trace (fee : ℕ) : (m : ℕ) → (s : A.CoreSearch) → Nat.log 2 s.E.index < m →
    A.PreparedTest × ℕ
  | 0,_,h => False.elim (Nat.not_lt_zero _ h)
  | m+1,s,h =>
    let z := match s.round with
      | .inl z => (z,0)
      | .inr v => trace fee m v.val (lt_of_lt_of_le v.property (Nat.le_of_lt_succ h))
    (z.1,cycle s fee + z.2)

theorem trace_eq (fee m : ℕ) (h : Nat.log 2 s.E.index < m) :
    trace fee m s h = (Relative.CoreSearch.walk m s h,follow fee m s h) := by
  induction m generalizing s with
  | zero => exact (Nat.not_lt_zero _ h).elim
  | succ m ih =>
    rw [trace,Relative.CoreSearch.walk,follow]
    cases s.round with
    | inl z => rfl
    | inr v => simp only [ih]

variable (A)

def choose (fee : ℕ) : A.PreparedTest × ℕ :=
  let s := Relative.CoreSearch.initial A A.denominator A.denominator_eq
  let z := trace fee (Fintype.card P ^ 2 + 1) s (Nat.lt_succ_of_le s.height)
  (z.1,denominator A fee + z.2)

theorem choice_eq (fee : ℕ) : (choose A fee).1 = A.findCore := by
  simp only [choose,trace_eq]
  rfl

include hn hd hP hf in
theorem choice_cost (hr : A.roots.length ≤ W^12) : (choose A fee).2 ≤ W^26719 := by
  have h₂ := (by decide : 2 ≤ 16).trans hn.large
  have hm := (Nat.pow_le_pow_left hn.degree 2).trans_eq (pow_mul W 6 2).symm
  have hx := Size.plus h₂ hm (Size.one (by omega : 1 ≤ W))
  simp only [choose,trace_eq]
  exact Size.plus h₂ (denominator_cost A hn hd hP hf hr)
    ((follow_cost hn hd hP hf _ hr _ _).trans (Size.mul hx (le_refl _)))

end
end GI.LogSquared.Wide.CoreSearch
