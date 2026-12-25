module

public import GIReduce.Vector.Affine.Induced.Finish

@[expose] public section

/-!
# Combined request bound at one principal leaf

All induced row pairs together cost at most the square of the module
dimension times the index allowance and the price of a position call.
There is one short-domain intersection before the scalar loop.
A failed last scalar test pays the same charge as a successful one.
-/

noncomputable section

namespace GI.Vector.Affine.Frame

open GI.FiniteAlgebra Module

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d}

open GI.Position.BudgetTest GI.Primitive

theorem LetterCover.cap_mono {x y : ℕ} (h : x ≤ y) : cap x ≤ cap y :=
  Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul
    (Nat.mul_le_mul_left _ (max_le_max_left _ h))
    (height_mono (height_mono (max_le_max_left _ h))))

def domainCost (d a m : ℕ) :=
  max (m+m*domainBound d a m) (max 1 d*m)

def positionCost (d a k R m : ℕ) :=
  m^2 * (indexBound d a R m * (LetterCover.cap (8*k*d)+1))

def scalarCost (d m n W : ℕ) :=
  (n^2+1) * (Restriction.Problem.localBound d m + W) + 1

namespace Chain

variable {a R k W : ℕ} [DecidableEq P] (C : N.Chain a R)
    (v w : N.V) (E : Short.Engine) (hs : N.action.Simple)

theorem positions (hR : 1 < R) (hm : N.dimension ≤ R^k) :
    C.total v w ≤ positionCost d a k R N.dimension :=
  (C.total_bound v w).trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul C.index
    (Nat.succ_le_succ (LetterCover.cap_mono (C.letters hR hm)))))

theorem adjust_bound (hw : Short.Rate E (domainCost d a N.dimension) W)
    (q : Option (GeneratorCoset N.G)) (hq : GI.FiniteAlgebra.Transport.answers q =
      C.projective v w) :
    (C.adjust v w E hs q hq).charge ≤ scalarCost d N.dimension (Fintype.card P) W := by
  cases q with
  | none => exact Nat.zero_le _
  | some b => exact (C.residual v w b hq).run_cost E hs (hw.mono (le_max_right _ _))

theorem finish_bound (hR : 1 < R) (hm : N.dimension ≤ R^k)
    (hw : Short.Rate E (domainCost d a N.dimension) W) :
    (C.finish v w E hs).charge ≤ positionCost d a k R N.dimension + W +
      scalarCost d N.dimension (Fintype.card P) W := by
  have h : (C.transport v w E).2 ≤ W := by
    rw [transport]
    cases C.allowed v w with
    | none => exact Nat.zero_le _
    | some t => exact hw (C.width_bound.trans (le_max_left _ _)) _ _
  exact Nat.add_le_add (Nat.add_le_add (C.positions v w hR hm) h)
    (C.adjust_bound v w E hs hw _ (C.transport_exact v w E))

end Chain
end GI.Vector.Affine.Frame
