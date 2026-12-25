module

public import GITheory.Auxiliary.SingleExponential.Components.Space
public import Mathlib.LinearAlgebra.Dimension.Constructions

@[expose] public section

/-!
# Charging one orbit of rectangles

The ambient algebra can be much larger than the space being charged.
Summing a tuple of rectangles embeds its full product into the charged
space, since each tuple component can be read back by a projection.
-/

noncomputable section

namespace GI.Auxiliary.SingleExponential.Components

open GI.Auxiliary.Residue

variable {F G W : Type*} [Field F] [Group G] [Ring W] [Algebra F W]

open GI.FiniteAlgebra Module

variable {P R : Family F G W} {V : Submodule F W}

theorem cut_other {z w : Address P R} (hne : z ≠ w) {x : W} (hx : x ∈ piece P R V w) :
    cut P R z x = 0 := by
  by_cases h : z.1 = w.1
  · have e : w.2 ≠ z.2 := fun he => hne (Prod.ext h he.symm)
    have hz : w.2.val.val * z.2.val.val = 0 := congrArg Subtype.val (label_mul_eq_zero e)
    change z.1.val.val * x * z.2.val.val = _
    rw [← (show x * w.2.val.val = x from hx.2.1),mul_assoc,mul_assoc,hz,mul_zero,mul_zero]
  have hz : z.1.val.val * w.1.val.val = 0 := congrArg Subtype.val (label_mul_eq_zero h)
  change z.1.val.val * x * z.2.val.val = _
  rw [← (show w.1.val.val * x = x from hx.2.2),← mul_assoc,hz,zero_mul,zero_mul]

variable {I : Type*} [Fintype I] (P R V) (s : I → Address P R)

def assemble : (∀ i, piece P R V (s i)) →ₗ[F] V where
  toFun t := ⟨∑ i, (t i).val,V.sum_mem (fun i _ => (t i).property.1)⟩
  map_add' _ _ := Subtype.ext (Finset.sum_add_distrib)
  map_smul' _ _ := Subtype.ext (Finset.smul_sum ..).symm

theorem recover (hs : Function.Injective s) (t : ∀ i, piece P R V (s i)) (i : I) :
    cut P R (s i) (assemble P R V s t).val = (t i).val := by
  classical
  change (s i).1.val.val * (∑ k, (t k).val) * (s i).2.val.val = _
  rw [Finset.mul_sum,Finset.sum_mul,Finset.sum_eq_single i]
  · exact cut_eq P R V (t i).property
  · exact fun k _ hk => cut_other (fun e => hk (hs e.symm)) (t k).property
  simp

theorem rank_sum [Module.Finite F W] (hs : Function.Injective s) :
    ∑ i, finrank F (piece P R V (s i)) ≤ finrank F V := by
  have hi : Function.Injective (assemble P R V s) := by
    intro x y h
    funext i
    apply Subtype.ext
    rw [← recover P R V s hs x i,h,recover P R V s hs y i]
  have h := LinearMap.finrank_le_finrank_of_injective hi
  rwa [finrank_pi_fintype] at h

namespace Invariant

variable {P R V} [Finite W] (h : Invariant P R V)
    {z w : Address P R} {g : G} (hg : (motion P R).act z g = w)
    {p r : Wˣ} (hp : P.allows g p) (hr : R.allows g r)

def equivalence :
    piece P R V z ≃ₗ[F] piece P R V w where
  toFun x := ⟨(r⁻¹).val*x.val*p.val,h.transfer hg hp hr x.property⟩
  invFun y := ⟨r.val*y.val*(p⁻¹).val,by
    simpa only [inv_inv] using h.transfer (((motion P R).act_eq_iff _ _ _).mp hg)
      (P.inverse hp) (R.inverse hr) y.property⟩
  left_inv x := Subtype.ext (show r.val*((r⁻¹).val*x.val*p.val)*(p⁻¹).val = x.val by
    simp only [mul_assoc,Units.mul_inv,mul_one,Units.mul_inv_cancel_left])
  right_inv y := Subtype.ext (show (r⁻¹).val*(r.val*y.val*(p⁻¹).val)*p.val = y.val by
    simp only [mul_assoc,Units.inv_mul,mul_one,Units.inv_mul_cancel_left])
  map_add' x y := Subtype.ext (show (r⁻¹).val*(x.val+y.val)*p.val = _ by rw [mul_add,add_mul]; rfl)
  map_smul' c x := Subtype.ext (show (r⁻¹).val*(c • x.val)*p.val = _ by
    rw [mul_smul_comm,smul_mul_assoc]; rfl)

include h hg in
theorem rank_eq : finrank F (piece P R V z) = finrank F (piece P R V w) :=
  (h.equivalence hg (P.base g) (R.base g)).finrank_eq

include h in
theorem orbit_rank [Module.Finite F W] (z : Address P R) (s : I → Address P R)
    (hs : Function.Injective s) (ho : ∀ i, ∃ g, (motion P R).act z g = s i) :
    Fintype.card I * finrank F (piece P R V z) ≤ finrank F V := by
  refine le_trans (le_of_eq ?_) (rank_sum P R V s hs)
  have eq (i : I) : finrank F (piece P R V (s i)) = finrank F (piece P R V z) := by
    obtain ⟨g,hg⟩ := ho i
    exact (h.rank_eq hg).symm
  simp only [eq,Finset.sum_const,Finset.card_univ,smul_eq_mul]

end Invariant

theorem orbit_square {t r m : ℕ} (h : t*r ≤ m) : t*r^2 ≤ m^2 := by
  rw [pow_two,← Nat.mul_assoc]
  by_cases ht : t = 0
  · simp [ht]
  rw [pow_two]
  exact Nat.mul_le_mul h ((Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero ht)).trans h)

end GI.Auxiliary.SingleExponential.Components
