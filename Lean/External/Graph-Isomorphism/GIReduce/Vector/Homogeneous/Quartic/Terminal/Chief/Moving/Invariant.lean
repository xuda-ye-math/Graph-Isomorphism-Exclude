module

public import GIReduce.Vector.Homogeneous.Quartic.Terminal.Chief.Moving.Complement
public import GIReduce.Vector.Homogeneous.Quartic.Terminal.Chief.Moving.Action
public import GIReduce.Bound.Ordinary.TopPrincipal.Quartic.Refinement

@[expose] public section

/-!
# Reading the active algebra as an invariant part of the native algebra

Inside a native slot, a matrix belongs to one simple component exactly
when conjugation by the corresponding quotient kernel fixes it. This
test takes place on the actual ambient representation.
-/

noncomputable section

namespace GI.Vector.Affine.Frame.Chief

open Module GI.FiniteAlgebra GI.Vector.Coordinates Decompose.Effective
open GI.Height.Compute GI.Abelian.Heavy.Compute

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0,0} p P d} (C : N.Chief) [DecidableEq P]

open ChiefSection

variable (j : C.ActivePerfect)

omit [DecidableEq P] in
private theorem active_rel (x : (C.upper j.val).group) :
    ∃ c : N.powerBase.Kˣ,
      ((C.powerAction j).act (C.activeSeries.project j x)).toLinearMap =
        (c : N.powerBase.K) • ((C.nativeAction j.val j.property.1).σ.act x.val).toLinearMap := by
  let A := C.nativeAction j.val j.property.1
  obtain ⟨c,h⟩ := A.agrees x
  let e := C.activeSeries.model j
  let y := project (C.lower j.val).group (C.upper j.val).group x
  refine ⟨c,?_⟩
  change (A.τ.act (e.symm (e y))).toLinearMap = _
  erw [MulEquiv.symm_apply_apply]
  exact LinearMap.ext h

private theorem commutes_conj {F X : Type} [Field F] [AddCommGroup X] [Module F X]
    (z : End F X) (a : X ≃ₗ[F] X) (c : Fˣ) :
    Commute z ((c : F) • a.toLinearMap) ↔ a.conj z = z := by
  change z * ((c : F) • a.toLinearMap) = (c : F) • a.toLinearMap * z ↔ _
  rw [mul_smul_comm,smul_mul_assoc,(smul_right_injective _ c.ne_zero).eq_iff]
  constructor
  · intro h
    apply LinearMap.ext
    intro y
    obtain ⟨x,rfl⟩ := a.surjective y
    rw [LinearEquiv.conj_apply_apply,LinearEquiv.symm_apply_apply]
    exact (LinearMap.congr_fun h x).symm
  intro h
  apply LinearMap.ext
  intro x
  have hu := LinearMap.congr_fun h (a x)
  rw [LinearEquiv.conj_apply_apply,LinearEquiv.symm_apply_apply] at hu
  exact hu.symm

omit [DecidableEq P] in
theorem active_commutes (z : End N.powerBase.K (Fin (C.nativeDim j.val) → N.powerBase.K))
    (x : (C.upper j.val).group) :
    Commute z ((C.powerAction j).act (C.activeSeries.project j x)).toLinearMap ↔
      N.powerBase.representation.onEnd.act x.val (C.nativeMap j.val z) = C.nativeMap j.val z := by
  obtain ⟨c,hc⟩ := C.active_rel j x
  rw [hc,commutes_conj,← (C.nativeAction j.val j.property.1).implements,
    (C.native_injective j.val).eq_iff]

theorem active_invariant (k : (C.activeMaps j).Index)
    (z : End N.powerBase.K (Fin (C.nativeDim j.val) → N.powerBase.K)) :
    z ∈ (C.simpleFactor j (C.activeIndex j k)).sub.range ↔
      ∀ x ∈ ((C.activeMaps j).p k).ker,
        N.powerBase.representation.onEnd.act x.val (C.nativeMap j.val z) = C.nativeMap j.val z := by
  rw [Power.component_iff _ _ _ _ (C.power_span j)]
  constructor
  · intro h x hx
    exact (C.active_commutes j z x).mp (h _ ((C.active_test j k x).mp hx))
  intro h t ht
  obtain ⟨x,rfl⟩ := C.activeSeries.onto j t
  exact (C.active_commutes j z x).mpr (h x ((C.active_test j k x).mpr ht))

end GI.Vector.Affine.Frame.Chief

