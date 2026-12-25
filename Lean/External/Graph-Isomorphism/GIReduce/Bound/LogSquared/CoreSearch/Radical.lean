module

public import GIReduce.Bound.LogSquared.CoreSearch.Centralizer
public import GIReduce.Vector.Homogeneous.Quartic.Cyclic.Search

@[expose] public section

/-!
# Radical rounds with a separate fee for the marked atom service
-/

set_option autoImplicit false
namespace GI.LogSquared.Wide.CoreSearch
noncomputable section
open GI.Vector.Homogeneous GI.Vector.Homogeneous.Split GI.Tables GI.Tables.Fixed GI.Bound
open GI.FiniteAlgebra GI.FiniteAlgebra.PermutationProgram
open GI.FiniteAlgebra.Dispatch.Cost.Power
variable {d m n W fee : ℕ}

def roundCost (d m fee : ℕ) :=
  fee + (AtomSearch.units m + (m^2 + 8) * SplitWork.probe m +
    (AtomSearch.traverse m (allowance d m) + (m + allowance d m + 1)^12) * SplitWork.probe m)

def computeCost (d m fee : ℕ) := (m^2 + 1)^2 * roundCost d m fee

theorem rounds {W : ℕ} (hW : 16 ≤ W) (hm : m ≤ W^6) (hf : (Scales.mk d).P ^ orbitPower ≤ W) (hc₀ : fee ≤ W) :
    roundCost d m fee ≤ W^290 := by
  have h₂ := (by decide : 2 ≤ 16).trans hW
  have hw := hW.trans (Nat.le_self_pow (by decide : 6 ≠ 0) _)
  have hb : allowance d m ≤ W^13 :=
    Size.mul ((Nat.pow_le_pow_left hm 2).trans_eq (pow_mul W 6 2).symm) (Size.one hf)
  have hl : AtomSearch.letters m ≤ W^18 :=
    (AtomSearch.letters_bound hw hm).trans_eq (pow_mul W 6 3).symm
  have hu : AtomSearch.units m ≤ W^192 :=
    (AtomSearch.units_bound hw hm).trans_eq (pow_mul W 6 32).symm
  have hp : SplitWork.probe m ≤ W^72 :=
    (AtomSearch.probe_bound hw hm).trans_eq (pow_mul W 6 12).symm
  have ht := Size.mul hb hl
  have hc : AtomSearch.traverse m (allowance d m) ≤ W^75 := by
    rw [AtomSearch.traverse,sq]
    exact Size.mul hb (Size.mul ht ht)
  have hs : m + allowance d m + 1 ≤ W^15 :=
    Size.plus h₂ (Size.plus h₂ hm hb) (Size.one (by omega))
  have hg : (m + allowance d m + 1)^12 ≤ W^180 :=
    (Nat.pow_le_pow_left hs _).trans_eq (pow_mul W 15 12).symm
  have ha : m^2 + 8 ≤ W^13 := Size.plus h₂
    ((Nat.pow_le_pow_left hm 2).trans_eq (pow_mul W 6 2).symm) (Size.one (by omega))
  exact Size.up h₂ (Size.plus h₂ (Size.one hc₀) (Size.plus h₂ (Size.plus h₂ hu (Size.mul ha hp))
    (Size.mul (Size.plus h₂ hc hg) hp))) (by decide)


theorem compute_priced (hw : 16 ≤ W) (hm : m ≤ W^6)
    (hP : (Scales.mk d).P ^ orbitPower ≤ W) (hf : fee ≤ W) :
    computeCost d m fee ≤ W^320 := by
  have h₂ := (by decide : 2 ≤ 16).trans hw
  have ha : m^2 + 1 ≤ W^13 := Size.plus h₂
    ((Nat.pow_le_pow_left hm 2).trans_eq (pow_mul W 6 2).symm) (Size.one (by omega))
  exact Size.up h₂ (Size.mul ((Nat.pow_le_pow_left ha 2).trans_eq (pow_mul W 13 2).symm)
    (rounds hw hm hP hf)) (by decide)

end
end GI.LogSquared.Wide.CoreSearch
