module

public import GIMachine.Quartic.Affine.Advance.Grade
public import GIMachine.Quartic.Binary.Valuation
public import GIMachine.First.Cap.Log
public import GIMachine.First.Quartic.Terminal.Digits

@[expose] public section

/-!
# Unary limits for the two image traversals

Every variable power is computed under an explicit cap. The logarithm
in the abelian bound is a floor, while the binary degree scale uses
the ceiling logarithm.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Principal

open Formula Image GI.Faithful GI.Vector.Affine
open GI.RAM.Quartic.Aligned.Common
open GI.Quartic.Inflation

namespace Grade

variable {α : Type} {Γ : Context α} {x y n : α → ℕ}

theorem power (hx : Num Γ x) (hy : Num Γ y) (hn : Num Γ n)
    (hp : ∀ i, 0 < x i) (hb : ∀ i, x i ^ y i ≤ n i) :
    Num Γ (fun i => x i ^ y i) := by
  let v := fun i j => ones (x i ^ j)
  let Δ := (Γ.reindex (@Prod.fst α ℕ)).adjoin (fun z => v z.1 z.2)
  have prev : Num Δ (fun z => x z.1 ^ z.2) := Word.input Δ none
  have next := prev.mul (hx.pull Prod.fst some (fun _ _ => rfl))
  refine Word.iterate (v := v) ?_ hy ?_ hn ?_
  · exact Word.congr (Num.const Γ 1).ones (fun i => congrArg ones (pow_zero (x i)).symm)
  · exact next.congr fun z => (pow_succ (x z.1) z.2).symm
  · intro i j hj
    rw [show v i j = ones _ from rfl,ones_length]
    exact (Nat.pow_le_pow_right (hp i) hj).trans (hb i)

variable {k : ℕ} (z : α → Descent.Leaf k) (a : ℕ)
    (hc : Num Γ (fun i => (z i).cap))

include hc

theorem abelian (hd : Num Γ (fun i => (z i).M.dimension)) :
    Num Γ (fun i => Frame.abelianCap (z i).M.dimension) := by
  have ht := Cap.fixed_power hd 2
  have hy := (GI.RAM.Quartic.Binary.log (GI.RAM.Quartic.Binary.ofNum ht)).add
    (Num.const _ 1)
  refine power ht hy (Cap.fixed_power hc (64 * Price.abelianPower k))
    (fun i => Nat.pow_pos (z i).hn) ?_
  intro i
  rw [pow_mul]
  exact (Price.abelian (Price.module_bound (z i).h)).trans
    (Nat.pow_le_pow_left (parameters (z i)) _)

theorem exceptional (hd : Num Γ (fun i => (z i).d)) :
    Num Γ (fun i => Job.Seed.cap (z i).d a) := by
  have hz : Num Γ (fun i => (Scales.mk (z i).d).P) := by
    refine GI.RAM.First.Quartic.Terminal.twoPow (Cap.square hd)
      (Cap.fixed_power hc 64) ?_
    intro i
    exact (Inflated.parameter (z i).d (z i).N).trans (parameters (z i))
  exact Cap.fixed_power hz (max 33 a)

end Grade
end GI.RAM.First.Quartic.Inflation.Affine.Principal
