module

public import GIReduce.Bound.LogSquared.CoreSearch.Denominator

@[expose] public section

/-!
# Growth operations at the stopped radical cost
-/

set_option autoImplicit false
namespace GI.LogSquared.Wide.CoreSearch
noncomputable section
open GI.Vector.Homogeneous GI.Vector.Homogeneous.Split GI.Tables GI.Tables.Fixed GI.Bound
open GI.FiniteAlgebra GI.FiniteAlgebra.PermutationProgram
open GI.FiniteAlgebra.Dispatch.Cost.Power
variable {d m n W fee : ℕ}

open GI.Vector.Homogeneous.Relative.CoreRates
set_option exponentiation.threshold 1024
def stage (d m w u g r fee : ℕ) :=
  (orbits m w (u^5) + orbits m w (u^2)) +
    (brackets m g + (computeCost d m fee * matrix w + (r+m^2)*compressionRate m m))

private theorem relax {B : Base} {a k r : ℕ} [h : Bound B a k] (he : k ≤ r) :
    a ≤ B.value^r :=
  h.bound.trans (Nat.pow_le_pow_right ((by decide : 0 < 16).trans_le B.large) he)

theorem stage_le {B : Base} {w u g r : ℕ} (hm : m ≤ B.value^6) (hw : w ≤ B.value^6) (hu : u ≤ B.value^6)
    (hg : g ≤ B.value^12) (hr : r ≤ B.value^12)
    (ha : computeCost d m fee ≤ B.value^320) :
    stage d m w u g r fee ≤ B.value^520 := by
  have he : u^5 ≤ B.value^30 := (Nat.pow_le_pow_left hu _).trans_eq (pow_mul _ 6 5).symm
  have hi : u^2 ≤ B.value^30 :=
    ((Nat.pow_le_pow_left hu _).trans_eq (pow_mul _ 6 2).symm).trans
      (Nat.pow_le_pow_right ((by decide : 0 < 16).trans_le B.large) (by decide))
  let _ : Bound B m 6 := ⟨hm⟩
  let _ : Bound B w 6 := ⟨hw⟩
  let _ : Bound B r 12 := ⟨hr⟩
  let _ : Bound B (orbits m w (u^5)) 512 := ⟨orbits_le hm hw he⟩
  let _ : Bound B (orbits m w (u^2)) 512 := ⟨orbits_le hm hw hi⟩
  let _ : Bound B (brackets m g) 512 := ⟨brackets_le hm hg⟩
  let _ : Bound B (computeCost d m fee) 320 := ⟨ha⟩
  unfold stage Relative.CoreRates.matrix
  apply relax (B := B)
  decide


open GI.Vector.Homogeneous.Terminal
set_option exponentiation.threshold 32768
variable {p u w v : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : GI.Vector.Affine.Frame.{0,0} p P d} (A : Relative N u w v)
    (hn : N.Bounds W) (hd : d ≤ W) (hP : (Scales.mk d).P ^ orbitPower ≤ W) (hf : fee ≤ W)

def growth (fee : ℕ) :=
  stage d (Fintype.card P) N.width u N.gens.length A.roots.length fee

include hn hP hf in
theorem growth_cost (hr : A.roots.length ≤ W^12) : growth A fee ≤ W^520 := by
  have hu : u ≤ N.dimension := by
    obtain ⟨M,_,he⟩ := A.model
    rw [N.dimension_eq,← he]
    exact LinearMap.finrank_le_finrank_of_injective M.diagonal_injective
  exact stage_le (B := ⟨W,hn.large⟩) hn.degree hn.width (hu.trans hn.dimension)
    hn.gens hr (compute_priced hn.large hn.degree hP hf)

end
end GI.LogSquared.Wide.CoreSearch
