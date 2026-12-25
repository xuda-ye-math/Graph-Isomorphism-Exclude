module

public import GIReduce.Bound.Ordinary.TopPrincipal.Quartic.Effective.SelectLift

@[expose] public section

/-!
# Reading a projective representative from prime-field equations

The displayed list spans the restriction of the matrix algebra to
the prime field. This lets the machine solve the equations over that
field. Every nonzero solution is a scalar multiple over the native
field of the same prescribed local operator.
-/

noncomputable section

namespace GI.Vector.Coordinates.ChiefSection.Action

open Module GI.FiniteAlgebra

variable {F K G U X : Type} [Field F] [Field K] [Algebra F K] [Group G]
    [AddCommGroup U] [Module F U] [Module K U] [IsScalarTower F K U]
    [AddCommGroup X] [Module K X]
    (ρ : LinearRight F G U) (g : G)
    (b : List (End F U)) (f : End K X →ₐ[K] End K U)
    (hb : ∀ A, A ∈ rowSpan F b ↔ ∃ T ∈ f.range, T.restrictScalars F = A)
    (L : X ≃ₗ[K] X)
    (he : ∀ A, ρ.onEnd.act g ((f A).restrictScalars F) = (f (L.conj A)).restrictScalars F)

theorem intertwines_span {T : End F U} (h : Intertwines ρ g b T)
    (v : End F U) (hv : v ∈ rowSpan F b) :
    T * v = ρ.onEnd.act g v * T := by
  induction hv using Submodule.span_induction with
  | mem x hx => exact h.2 x hx
  | zero => rw [mul_zero,map_zero,zero_mul]
  | add x y _ _ hx hy => rw [mul_add,map_add,add_mul,hx,hy]
  | smul c x _ hx => rw [mul_smul_comm,map_smul,smul_mul_assoc,hx]

include hb he

theorem displayed_intertwines :
    Intertwines ρ g b ((f L.toLinearMap).restrictScalars F) := by
  refine ⟨(hb _).mpr ⟨_,⟨_,rfl⟩,rfl⟩,fun v hv => ?_⟩
  obtain ⟨_,⟨A,rfl⟩,rfl⟩ := (hb v).mp (row_mem hv)
  erw [he]
  have ht : L.toLinearMap * A = (L.conj A) * L.toLinearMap := by
    apply LinearMap.ext
    intro x
    change L (A x) = L (A (L.symm (L x)))
    rw [LinearEquiv.symm_apply_apply]
  exact LinearMap.ext fun x => LinearMap.congr_fun
    (show f L.toLinearMap * f A = f (L.conj A) * f L.toLinearMap by rw [← map_mul,ht,map_mul]) x

variable (hi : Function.Injective f)
include hi

theorem displayed_solution (T : End F U) (hn : T ≠ 0) (ht : Intertwines ρ g b T) :
    ∃ c : Kˣ, ((c : K) • f L.toLinearMap).restrictScalars F = T := by
  obtain ⟨_,⟨t,rfl⟩,rfl⟩ := (hb T).mp ht.1
  have eq (A : End K X) : t * A = L.conj A * t := by
    have h := intertwines_span ρ g b ht ((f A).restrictScalars F)
      ((hb _).mpr ⟨_,⟨_,rfl⟩,rfl⟩)
    rw [he] at h
    apply hi
    rw [map_mul,map_mul]
    exact LinearMap.ext fun x => LinearMap.congr_fun h x
  have nt : t ≠ 0 := fun e => hn (by rw [e,map_zero];rfl)
  obtain ⟨w,hw⟩ : ∃ w, t w ≠ 0 := not_forall.mp fun h => nt (LinearMap.ext h)
  have hw' : w ≠ 0 := fun e => hw (by rw [e,map_zero])
  obtain ⟨d,hd⟩ := Module.Projective.exists_dual_eq_one K hw'
  let c := d (L.symm (t w))
  have h : t = c • L.toLinearMap := by
    apply LinearMap.ext
    intro x
    have ha := LinearMap.congr_fun (eq (d.smulRight x)) w
    change t (d w • x) = L (c • x) at ha
    rw [hd,one_smul,map_smul] at ha
    exact ha
  have nc : c ≠ 0 := fun hz => nt (by rw [h,hz,zero_smul])
  refine ⟨Units.mk0 c nc,?_⟩
  change (c • f L.toLinearMap).restrictScalars F = (f t).restrictScalars F
  rw [h,map_smul]

variable [Nontrivial X] [DecidableEq F]

theorem displayed_selected (a : Coordinates F (End F U)) :
    selected ρ g b a ≠ 0 ∧
    ∃ c : Kˣ, ((c : K) • f L.toLinearMap).restrictScalars F = selected ρ g b a := by
  have hu : (f L.toLinearMap).restrictScalars F ≠ 0 := by
    intro h
    have e : L.toLinearMap = 0 := hi (by
      rw [map_zero]
      exact LinearMap.ext fun x => LinearMap.congr_fun h x)
    obtain ⟨x,hx⟩ := exists_ne (0 : X)
    exact hx (L.injective ((LinearMap.congr_fun e x).trans (map_zero _).symm))
  have h := selected_spec ρ g b a ⟨_,hu,displayed_intertwines ρ g b f hb L he⟩
  exact ⟨h.1,displayed_solution ρ g b f hb L he hi _ h.1 h.2⟩

end GI.Vector.Coordinates.ChiefSection.Action

