module

public import GIReduce.Bound.LogSquared.Central.Shortlist

@[expose] public section

/-!
# Price of restoring a projected homogeneous table

The number and degree of the digit tests do not depend on how many
additional projective solutions were removed by the grid.
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Central
open GI.FiniteAlgebra GI.Vector.Affine GI.Vector.Affine.Frame
variable {p d a r k : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d} {K : N.NormalNode}

namespace Clamp
open GI.FiniteAlgebra.Transport Equiv
variable [DecidableEq P] (C : Compact N r) (v w : N.V)
    (M : C.val.last.Grid) (hm : C.val.last.GoodGrid v w M)
open GI.LogSquaredBudget (sum product constant)
variable (B : Cyclic.Block) (hs : N.action.Simple) {s : ℕ} (h : N.Envelope k s)

include h in
theorem adjustment (q : Option (GeneratorCoset N.G)) (lo : {g | N.action.act g v = w} ⊆ answers q)
    (hq : answers q ⊆ C.val.projective v w) :
    (adjust C.val v w (engine B) hs q lo hq).charge ≤
      LogSquaredBudget (digitA k B.fee) (digitB k B.fee) s d := by
  cases q with
  | none => exact Nat.zero_le _
  | some z =>
    have hw : Short.Rate (engine B) (max 1 d * N.dimension)
        (LogSquaredBudget (testA k B.fee) (testB k B.fee) s d) :=
      Short.Rate.mono (rate B k d s) (scalar h)
    have ht := sum (product (sum (pointSquare h) (constant 1 s d))
      (sum (local_bound h) (le_refl (LogSquaredBudget (testA k B.fee) (testB k B.fee) s d))))
      (constant 1 s d)
    simp only [Nat.zero_add,Nat.add_zero] at ht
    exact ((residual C.val v w z hq).run_cost (engine B) hs hw).trans ht

def refineA (k c : ℕ) := testA (degree k) c + digitA k c
def refineB (k c : ℕ) := testB (degree k) c + digitB k c + 1

include h in
theorem grid_bound :
    (refineGrid C v w M hm B hs).charge ≤
      LogSquaredBudget (refineA k B.fee) (refineB k B.fee) s d := by
  have he := pull_exact C v w M hm B
  exact sum (pull_cost C M B h)
    (adjustment C v w B hs h _ ((lower C v w M hm hs).trans he.ge)
      (he.le.trans (upper C v w M hm)))

end Clamp
end GI.LogSquared.Central
