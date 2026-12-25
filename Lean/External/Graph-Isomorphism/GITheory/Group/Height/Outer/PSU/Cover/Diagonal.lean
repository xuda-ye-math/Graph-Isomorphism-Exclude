module

public import GITheory.Group.Height.Outer.PSU.Basic
public import GITheory.Group.Height.Outer.PSU.Base.Field

@[expose] public section

/-!
# Extending middle isometries to the special unitary group

For a middle isometry of determinant d, choose a nonzero a with
a d = star a. Scaling the two outer coordinates by a and the inverse
of star a then preserves the form and makes the total determinant one.
This includes arbitrary coordinate permutations and unitary scalings.
-/

namespace GI.Height.OuterBudget.Unitary

open Matrix

variable {F ι : Type*} [Field F] [StarRing F] [Fintype ι] {z : F}

theorem det_norm_one (f : (ι → F) →ₗ[F] (ι → F))
    (hf : ∀ x y, B (f x) (f y) = B x y) : star f.det * f.det = 1 := by
  classical
  have hu : LinearMap.toMatrix' f ∈ unitaryGroup ι F := by
    apply (Hermitian.unitary_iff _).mpr
    intro x y
    rw [LinearMap.toMatrix'_mulVec,LinearMap.toMatrix'_mulVec]
    exact hf x y
  have h := congrArg Matrix.det (mem_unitaryGroup_iff'.mp hu)
  rw [Matrix.det_mul,Matrix.det_one] at h
  change (LinearMap.toMatrix' f)ᴴ.det * (LinearMap.toMatrix' f).det = 1 at h
  rwa [Matrix.det_conjTranspose,LinearMap.det_toMatrix'] at h

theorem exists_compensator (hz : star z ≠ z) {d : F} (hd : star d * d = 1) :
    ∃ a : F, a ≠ 0 ∧ a * d = star a := by
  obtain ⟨b,hb,he⟩ := hilbert90 hz d hd
  refine ⟨star b,star_ne_zero.mpr hb,?_⟩
  rw [star_star,mul_comm]
  exact ((div_eq_iff (star_ne_zero.mpr hb)).mp he).symm

/-- The middle block may be any linear isometry, in any characteristic. -/
theorem exists_compensated (hz : star z ≠ z) (f : (ι → F) →ₗ[F] (ι → F))
    (hf : ∀ x y, B (f x) (f y) = B x y) :
    ∃ g : SU ι F, ∃ a b : F, a ≠ 0 ∧ b ≠ 0 ∧
      ∀ t w r, g.val (t,w,r) = (a*t,f w,b*r) := by
  obtain ⟨a,ha,hd⟩ := exists_compensator hz (det_norm_one f hf)
  have hs : star a ≠ 0 := by simpa using ha
  let u := (LinearMap.mulLeft F a).prodMap (f.prodMap (LinearMap.mulLeft F (star a)⁻¹))
  have hu : u.det = 1 := by
    unfold u
    rw [LinearMap.det_prodMap,LinearMap.det_prodMap,LinearMap.det_mulLeft,
      LinearMap.det_mulLeft,← mul_assoc,hd,mul_inv_cancel₀ hs]
  let g := u.equivOfDetNeZero (by rw [hu]; exact one_ne_zero)
  have hg : g ∈ SU ι F := by
    apply (mem_SU g).mpr
    refine ⟨?_,Units.ext ?_⟩
    · intro v w
      change star (a * v.1) * ((star a)⁻¹ * w.2.2) +
        star ((star a)⁻¹ * v.2.2) * (a * w.1) + B (f v.2.1) (f w.2.1) = _
      rw [star_mul,star_mul,star_inv₀,star_star,hf,mul_assoc,← mul_assoc (star a),
        mul_inv_cancel₀ hs,one_mul,mul_assoc,← mul_assoc a⁻¹,inv_mul_cancel₀ ha,one_mul]
      rfl
    · rw [LinearEquiv.coe_det]
      exact hu
  exact ⟨⟨g,hg⟩,a,(star a)⁻¹,ha,inv_ne_zero hs,fun _ _ _ => rfl⟩

theorem exists_permute (hz : star z ≠ z) (σ : Equiv.Perm ι) :
    ∃ g : SU ι F, ∃ a b : F, a ≠ 0 ∧ b ≠ 0 ∧
      ∀ t w r, g.val (t,w,r) = (a*t,fun k => w (σ k),b*r) :=
  exists_compensated hz (LinearEquiv.funCongrLeft F F σ).toLinearMap
    (fun x y => Equiv.sum_comp σ fun i => star (x i) * y i)

variable [DecidableEq ι]

theorem exists_swap (hz : star z ≠ z) (i j : ι) :
    ∃ g : SU ι F, ∃ a b : F, a ≠ 0 ∧ b ≠ 0 ∧
      ∀ t w r, g.val (t,w,r) = (a*t,fun k => w (Equiv.swap i j k),b*r) :=
  exists_permute hz (Equiv.swap i j)

theorem exists_scale (hz : star z ≠ z) (i : ι) :
    ∃ g : SU ι F, ∃ a b c : F, a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 1 ∧
      ∀ t w r, g.val (t,w,r) = (a*t,fun j => if j = i then c * w j else w j,b*r) := by
  have h₀ : z ≠ 0 := by rintro rfl; exact hz (star_zero F)
  have hs : star z ≠ 0 := by simpa using h₀
  let c := star z / z
  have hc : c ≠ 1 := fun h => hz ((div_eq_one_iff_eq h₀).mp h)
  have hd : star c * c = 1 := by
    unfold c
    rw [star_div₀,star_star,div_mul_div_comm,mul_comm z,div_self (mul_ne_zero hs h₀)]
  let d (j : ι) := if j = i then c else 1
  let f : (ι → F) →ₗ[F] (ι → F) :=
    LinearMap.pi fun j => (LinearMap.mulLeft F (d j)).comp (LinearMap.proj j)
  have hf : ∀ x y, B (f x) (f y) = B x y := by
    intro x y
    apply Finset.sum_congr rfl
    intro j _
    change star (d j * x j) * (d j * y j) = _
    have hj : star (d j) * d j = 1 := by
      by_cases h : j = i <;> simp [d,h,hd]
    rw [star_mul,mul_assoc,← mul_assoc (star (d j)),hj,one_mul]
  obtain ⟨g,a,b,ha,hb,hg⟩ := exists_compensated hz f hf
  refine ⟨g,a,b,c,ha,hb,hc,fun t w r => ?_⟩
  rw [hg]
  congr 2
  funext j
  change d j * w j = _
  by_cases h : j = i <;> simp [d,h]

end GI.Height.OuterBudget.Unitary
