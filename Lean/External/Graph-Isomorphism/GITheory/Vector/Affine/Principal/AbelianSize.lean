module

public import GITheory.Vector.Affine.Principal.Eigen
public import Mathlib.GroupTheory.Commutator.Basic

@[expose] public section

/-!
# The projective order of an abelian layer

The scalar commutator characters of distinct projective elements differ.
The corresponding matrices are joint eigenvectors of conjugation, so
there can be at most as many as the dimension of the layer algebra.
-/

namespace GI.Vector.Affine.Slots

open Module
open scoped commutatorElement

theorem commute_difference {U : Type*} [Group U] (a b c : U)
    (h : ⁅a,b⁆ = ⁅a,c⁆) : a*(c⁻¹*b) = c⁻¹*b*a := by
  have he : b*a⁻¹*b⁻¹ = c*a⁻¹*c⁻¹ := by
    apply mul_left_cancel (a := a)
    simpa only [commutatorElement_def,mul_assoc] using h
  have hk := congrArg (fun z => c⁻¹ * z * b) he
  have hc : Commute a⁻¹ (c⁻¹*b) := by
    rw [commute_iff_eq]
    simpa [mul_assoc] using hk.symm
  simpa using hc.inv_left.eq

variable {E A U M : Type*} [Field E] [Ring A] [Algebra E A]
    [Group U] [Group M] (f : U →* Aˣ) (q : U →* M)
    (hs : Function.Surjective q) (hc : ∀ u, (∀ v, f v * f u = f u * f v) → q u = 1)

def conjugate (E : Type*) [Field E] [Algebra E A] (a : Aˣ) : End E A :=
  (LinearMap.mulRight E (↑a⁻¹ : A)).comp (LinearMap.mulLeft E (a : A))

include hs hc in
theorem abelian_size [Nontrivial A] [Module.Finite E A] [Finite M]
    (h : ∀ x y : U, ∃ c : E, (↑(f ⁅x,y⁆) : A) = algebraMap E A c) :
    Nat.card M ≤ finrank E A := by
  classical
  let _ := Fintype.ofFinite M
  choose r hr using hs
  choose a ha using h
  let c (i : M) (j : U) := a j (r i)
  let z (i : M) : A := ↑(f (r i))
  have hi : Function.Injective c := by
    intro i k he
    have hh : q ((r k)⁻¹ * r i) = 1 := by
      apply hc
      intro v
      rw [map_mul,map_inv]
      apply commute_difference
      rw [← map_commutatorElement,← map_commutatorElement,← Units.val_inj,ha,ha]
      exact congrArg (algebraMap E A) (congrFun he v)
    rwa [map_mul,map_inv,hr,hr,inv_mul_eq_one,eq_comm] at hh
  have hz (i : M) : z i ≠ 0 := Units.ne_zero _
  have ht (i : M) (j : U) : conjugate E (f j) (z i) = c i j • z i := by
    change ((f j : A) * ↑(f (r i))) * ↑(f j)⁻¹ = _
    rw [Algebra.smul_def,show c i j = a j (r i) from rfl,← ha,map_commutatorElement,
      commutatorElement_def,Units.val_mul,Units.val_mul,Units.val_mul]
    simp only [z,mul_assoc,Units.inv_mul,mul_one]
  rw [Nat.card_eq_fintype_card]
  exact (joint_independent (fun j => conjugate E (f j)) z c hz hi ht).fintype_card_le_finrank

end GI.Vector.Affine.Slots
