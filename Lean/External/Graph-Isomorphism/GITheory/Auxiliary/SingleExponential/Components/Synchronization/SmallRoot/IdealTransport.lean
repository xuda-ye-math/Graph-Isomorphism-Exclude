module

public import GITheory.Auxiliary.SingleExponential.Components.Synchronization.SmallRoot.Idempotent
public import GITheory.Auxiliary.SingleExponential.Components.Synchronization.SmallRoot.Operator
public import GITheory.Auxiliary.SingleExponential.Components.Synchronization.Tree.Table
public import GITheory.Auxiliary.SingleExponential.Components.Ideals.Motion

@[expose] public section

/-!
# Exact radical comparisons as transport of left ideals

At the target the chosen unit corrects the pullback at the identity.
This retains the identity twist of the given motion. It also permits
a change of coordinates by arbitrary algebra equivalences.
-/

noncomputable section
set_option autoImplicit false

namespace GI.Auxiliary.SingleExponential.Components.Synchronization.SmallRoot

open GI.FiniteAlgebra GI.Position.Batches Module MulOpposite

open GI.Auxiliary.SingleExponential.Operators Ideals Subfields

namespace IdealRows

section Ideals

variable {F A B : Type*} [Field F] [Ring A] [Ring B] [Algebra F A] [Algebra F B]

def transported (e : A ≃ₐ[F] B) (U : Ideal A) : Ideal B :=
  Ideal.comap e.symm.toRingEquiv.toRingHom U

theorem transported_mem (e : A ≃ₐ[F] B) (U : Ideal A) (x : A) :
    e x ∈ transported e U ↔ x ∈ U := by
  change e.symm (e x) ∈ U ↔ _
  rw [e.symm_apply_apply]

theorem transported_presents (e : A ≃ₐ[F] B) {U : Ideal A} {x : A} (h : PresentsIdeal U x) :
    PresentsIdeal (transported e U) (e x) := by
  refine ⟨(transported_mem e _ _).mpr h.mem, fun r hr => ?_⟩
  obtain ⟨y,rfl⟩ := e.surjective r
  rw [← map_mul,h.fixed _ ((transported_mem e _ _).mp hr)]

theorem inner_iff (U V : Ideal A) (s : Aˣ) :
    Maps (U.restrictScalars F) (V.restrictScalars F) (inner F s) ↔
    ∀ x, x ∈ U ↔ x * s.val ∈ V := by
  have e (x : A) : inner F s (x * s.val) ∈ U ↔ x ∈ U := by
    change s.val * (x * s.val) * (s⁻¹).val ∈ U ↔ _
    rw [mul_assoc,mul_assoc,Units.mul_inv,mul_one]
    refine ⟨fun h => ?_,U.mul_mem_left s.val⟩
    simpa only [Units.inv_mul_cancel_left] using U.mul_mem_left (s⁻¹).val h
  constructor
  · exact fun h x => (e x).symm.trans (h _).symm
  intro h y
  obtain ⟨x,rfl⟩ : ∃ x, y = x * s.val := ⟨_,(Units.inv_mul_cancel_right y s).symm⟩
  exact (h x).symm.trans (e x).symm

end Ideals

variable {F G I Z : Type} [Field F] [Group G] {ρ : RightAction G I}
    {C : I → Type} [∀ i, Ring (C i)] [∀ i, Algebra F (C i)]
    {M : Motion F ρ C} {σ : RightAction G Z} {c : Z → I}
    (D : Leaves M σ c)

def source (z : Z) := radicalIdeal (D.K z)

def turn (z : Z) := carry (M.pull (ρ.act_one (c z))) (D.V z)

def target (z : Z) := transported (turn D z).symm (source D z)

theorem source_maps (z : Z) (g : G) :
    Maps ((source D z).restrictScalars F) ((source D (σ.act z g)).restrictScalars F)
      (carry (M.pull (D.step z g)) (D.U z g)) := by
  intro x
  have h := radicalIdeal_map_iff (D.K (σ.act z g)) (stepEquiv D z g) x
  rw [map_K_stepEquiv] at h
  exact h.symm

theorem target_maps (z : Z) (g : G) :
    Maps ((source D z).restrictScalars F) ((target D (σ.act z g)).restrictScalars F)
      (carry (M.pull (D.step z g)) (targetUnit D z g)) := by
  have e : Maps ((source D (σ.act z g)).restrictScalars F)
      ((target D (σ.act z g)).restrictScalars F) (turn D (σ.act z g)) := fun _ => Iff.rfl
  simpa only [mul_one,targetUnit] using maps_product M (source_maps D z g) e

variable [∀ i, Finite (C i)]
    (hp : ∀ z, radicalAlgebra (D.K z) ≠ ⊤)

theorem target_iff (z : Z) (g : G) (u : (C (c z))ˣ) :
    u ∈ (radicalLeaves D hp).T z g ↔
    Maps ((source D z).restrictScalars F) ((target D (σ.act z g)).restrictScalars F)
      (carry (M.pull (D.step z g)) u) := by
  have e : targetUnit D z g ∈ (radicalLeaves D hp).T z g :=
    radicalLeaves_T_subset D hp z g (targetUnit_mem D z g)
  have s : stable .left ((source D z).restrictScalars F) :=
    fun _ h a => (source D z).mul_mem_left a h
  rw [target_iff_single _ _ _ e]
  exact ⟨Maps.change s (target_maps D z g), fun h => Maps.ratio s h (target_maps D z g)⟩

end IdealRows

end GI.Auxiliary.SingleExponential.Components.Synchronization.SmallRoot
