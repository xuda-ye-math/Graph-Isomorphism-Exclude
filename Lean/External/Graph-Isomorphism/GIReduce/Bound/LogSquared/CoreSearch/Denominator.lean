module

public import GIReduce.Bound.LogSquared.CoreSearch.Radical

@[expose] public section

/-!
# Relative linear kernel with the new radical budget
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
    {N : GI.Vector.Affine.Frame.{0,0} p P d} (A : Relative N u w v)
    (hn : N.Bounds W) (hd : d ≤ W) (hP : (Scales.mk d).P ^ orbitPower ≤ W) (hf : fee ≤ W)

open GI.Vector.Homogeneous.Terminal.Radical.Linear

def kernelUnits [DecidableEq P] (N : GI.Vector.Affine.Frame.{0,0} p P d) (fee : ℕ) :=
  let m := Fintype.card P
  (N.gens.length + m^2) * compressionRate m m +
    computeCost d m fee * (N.width+1)^6 +
    Dispatch.Cost.Transition.affine (Radical.Operator.equation (N.restrict (rows N)) (soluble N))

variable [DecidableEq P]

include hn hd hP hf in
theorem kernel_cost : kernelUnits N fee ≤ W^26716 := by
  have h₂ := (by decide : 2 ≤ 16).trans hn.large
  have hc := Radical.compression hn.large hn.degree
  have hl := Size.add h₂ hn.gens ((Nat.pow_le_pow_left hn.degree 2).trans_eq (pow_mul W 6 2).symm)
  have ht : N.width + 1 ≤ W^7 := Size.plus h₂ hn.width (Size.one (by omega))
  have hv := Size.mul (compute_priced hn.large hn.degree hP hf)
    ((Nat.pow_le_pow_left ht 6).trans_eq (pow_mul W 7 6).symm)
  have ho := Radical.Operator.units (N.restrict (rows N)) (soluble N)
    (Radical.restrict hn _ (short N)) hd
  exact Size.plus h₂ (Size.plus h₂ (Size.mul hl hc) hv) ho

def denominator (fee : ℕ) :=
  let m := Fintype.card P
  A.readCost + (kernelUnits (N.restrict A.compactRoots) fee + m^2 * compressionRate m m)

include hn hd hP hf in
theorem denominator_cost (hr : A.roots.length ≤ W^12) : denominator A fee ≤ W^26718 := by
  have h₂ := (by decide : 2 ≤ 16).trans hn.large
  have hl := (Nat.pow_le_pow_left hn.degree 2).trans_eq (pow_mul W 6 2).symm
  have hc := Radical.compression hn.large hn.degree
  have he := kernel_cost (Radical.restrict hn _ A.compactRoots_bound) hd hP hf
  exact Size.plus h₂ (Size.mul hr hc) (Size.plus h₂ he (Size.mul hl hc))

end
end GI.LogSquared.Wide.CoreSearch
