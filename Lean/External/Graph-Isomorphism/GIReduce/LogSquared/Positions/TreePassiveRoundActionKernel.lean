module

public import GIReduce.LogSquared.Positions.TreePassiveRoundSylowLift

@[expose] public section

/-!
# The joint matrix image suffices on a subgroup killed by the passive action
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Passive
open Function Subgroup
variable {B I P : Type} [Group B] [Group P] {U : I → Type} [∀ i, Group (U i)]
    (A : Named B I) (σ : B →* P) (label : ∀ i, B →* U i)
    (data : Labels A σ label)

def matrixRead := MonoidHom.pi fun i => (A.action i).vectors.toPerm

include data in
theorem matrix_central : σ.ker ⊓ (matrixRead A).ker ≤ center B := by
  intro z hz
  have hp : σ z = 1 := hz.1
  have hc (i : I) : label i z ∈ center (U i) :=
    data.central i z (((A.action i).vectors.ker_iff_fixed z).mp
      (MonoidHom.mem_ker.mpr (congrFun (MonoidHom.mem_ker.mp hz.2) i)))
  apply mem_center_iff.mpr
  intro y
  apply mul_inv_eq_one.mp
  apply data.detect
  · rw [map_mul,map_inv,map_mul,map_mul,hp,one_mul,mul_one,mul_inv_cancel]
  intro i
  rw [map_mul,map_inv,map_mul,map_mul,mem_center_iff.mp (hc i) (label i y),mul_inv_cancel]

def primaryOn (p : ℕ) (D : Subgroup B) : Prop :=
  ∀ x ∈ D, ∀ i, ∃ k : ℕ, ∀ v, (A.action i).act (x^(p^k)) v = v

theorem primary_image [Fintype I] {p : ℕ} {D : Subgroup B} (h : primaryOn A p D) :
    IsPGroup p (D.map (matrixRead A)) := by
  rintro ⟨_,x,hx,rfl⟩
  choose n hn using h x hx
  refine ⟨∑ i, n i, Subtype.ext ?_⟩
  change (matrixRead A x)^(p^∑ i, n i) = 1
  funext i
  rw [Pi.pow_apply]
  have hm : (matrixRead A x i)^(p^n i) = 1 := by
    change ((A.action i).vectors.toPerm x)^(p^n i) = 1
    rw [← map_pow]
    exact ((A.action i).vectors.ker_iff_fixed _).mpr (hn i)
  apply orderOf_dvd_iff_pow_eq_one.mp
  exact (orderOf_dvd_of_pow_eq_one hm).trans
    (pow_dvd_pow p (Finset.single_le_sum (f := n) (fun j _ => Nat.zero_le _) (Finset.mem_univ i)))

end Passive

end Mixed
end GI.LogSquared.Positions
end

