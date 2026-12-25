module

public import GIReduce.Bound.LogSquared.CoreSearch.Growth

@[expose] public section

/-!
# Billing the selected atom at each socle descent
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

def prepare (s t : List N.G) (fee : ℕ) :=
  let m := Fintype.card P
  (A.scanCost s + (Expenses.labels p m N.width (m^2) +
    (Expenses.residual m (allowance d m) t.length s.length +
      s.length * compressionRate m m))) + (m^2+1)*fee

include hn hd in
theorem scan_cost (s : List N.G) (hs : s.length ≤ Fintype.card P ^ 2) :
    A.scanCost s ≤ W^256 := by
  have hm := (Nat.pow_le_pow_left hn.degree 2).trans_eq (pow_mul W 6 2).symm
  rw [Relative.scanCost,List.length_map]
  exact Expenses.labels_bound (B := ⟨W,hn.large⟩)
    (hn.characteristic.trans hd) hn.degree hn.width (hs.trans hm)

include hn hd hP hf in
theorem prepare_cost (s t : List N.G)
    (hs : s.length ≤ Fintype.card P ^ 2) (ht : t.length ≤ Fintype.card P ^ 2) :
    prepare A s t fee ≤ W^565 := by
  have hm := (Nat.pow_le_pow_left hn.degree 2).trans_eq (pow_mul W 6 2).symm
  have ha : allowance d (Fintype.card P) ≤ W^13 := Size.mul hm (Size.one hP)
  have h₂ := (by decide : 2 ≤ 16).trans hn.large
  have hx := Size.plus h₂ hm (Size.one (by omega : 1 ≤ W))
  rw [prepare,Relative.scanCost,List.length_map]
  exact Size.plus h₂ (Expenses.both_bound (B := ⟨W,hn.large⟩)
    (hn.characteristic.trans hd) hn.degree hn.width ha (ht.trans hm) (hs.trans hm))
    (Size.mul hx (Size.one hf))

end
end GI.LogSquared.Wide.CoreSearch
