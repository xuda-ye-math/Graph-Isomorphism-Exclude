module

public import GIMachine.Quartic.Affine.Advance.Arithmetic
public import GIMachine.SingleExponential.Affine.Advance.Grade
public import GIMachine.SingleExponential.Affine.Descent.Problem
public import GIReduce.Bound.SingleExponential.Inflation.Scale

@[expose] public section

/-!
# Unary limits for the two image traversals
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Principal

open Formula Image GI.Faithful GI.Vector.Affine
open GI.RAM.Quartic.Aligned.Common
open GI.SingleExponential.Inflation

namespace Grade

variable {α : Type} {Γ : Context α} {x y n : α → ℕ}

variable {k : ℕ} (z : α → Descent.Leaf k) (a : ℕ)
    (hc : Num Γ (fun i => (z i).singleExponentialCap))

include hc

theorem singleExponentialAbelian (hd : Num Γ (fun i => (z i).M.dimension)) :
    Num Γ (fun i => Frame.abelianCap (z i).M.dimension) := by
  have ht := Cap.fixed_power hd 2
  have hy := (GI.RAM.Quartic.Binary.log (GI.RAM.Quartic.Binary.ofNum ht)).add
    (Num.const _ 1)
  refine power ht hy (Cap.fixed_power hc (64 * Price.abelianPower k))
    (fun i => Nat.pow_pos (z i).hn) ?_
  intro i
  rw [pow_mul]
  exact (Price.abelian (Price.module_bound (z i).h)).trans
    (Nat.pow_le_pow_left (singleExponentialParameters (z i)) _)

theorem singleExponentialExceptional (hd : Num Γ (fun i => (z i).d)) :
    Num Γ (fun i => Job.Seed.cap (z i).d a) := by
  have hz : Num Γ (fun i => (Scales.mk (z i).d).P) := by
    refine GI.RAM.First.Quartic.Terminal.twoPow (Cap.square hd)
      (Cap.fixed_power hc 64) ?_
    intro i
    exact (Inflated.parameter (z i).d (z i).N).trans (singleExponentialParameters (z i))
  exact Cap.fixed_power hz (max 33 a)

end Grade
end GI.RAM.First.Quartic.Inflation.Affine.Principal
