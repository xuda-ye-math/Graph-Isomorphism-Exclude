module

public import GITheory.Auxiliary.SingleExponential.Operators.Simple
public import GITheory.Auxiliary.SingleExponential.Operators.Column

@[expose] public section

/-!
# Restriction to one simple factor

The small-orbit proof uses the corner algebra. Its displayed tests can
all be written in the original coordinates, by imposing the equation
that multiplication by the central idempotent fixes the unknown.
-/

noncomputable section
set_option autoImplicit false

namespace GI.Auxiliary.SingleExponential.Operators.Escape

open GI.FiniteAlgebra Components Module Submodule
open scoped commutatorElement

variable {F G A : Type} [Field F] [Group G] [Ring A] [Algebra F A]
    (ρ : G →* A ≃ₐ[F] A) (J : Subalgebra F A) (e : Label A)

def localAction : stabilizer ρ e →* Corner e ≃ₐ[F] Corner e where
  toFun g := transport (ρ g.val) (fixes ρ e g)
  map_one' := by
    ext x
    apply Subtype.ext
    change ρ 1 x.val = x.val
    rw [map_one,AlgEquiv.one_apply]
  map_mul' a b := by
    ext x
    apply Subtype.ext
    change ρ (a.val*b.val) x.val = ρ a.val (ρ b.val x.val)
    rw [map_mul,AlgEquiv.mul_apply]

def embed (F : Type) [Field F] [Algebra F A] : Corner e →ₗ[F] A where
  toFun x := x.val
  map_add' _ _ := rfl
  map_smul' r x := by
    rw [Algebra.smul_def,Algebra.smul_def]
    change algebraMap F A r * e.val * x.val = algebraMap F A r * x.val
    rw [mul_assoc, ((Subsemigroup.mem_corner_iff e.property.1).mp x.property).1]

def slab (F : Type) [Field F] [Algebra F A] : Submodule F A :=
  LinearMap.ker (LinearMap.mulRight F e.val - LinearMap.id)

theorem mem_slab (x : A) : x ∈ slab e F ↔ x * e.val = x := by
  rw [slab,LinearMap.mem_ker,LinearMap.sub_apply,sub_eq_zero]
  rfl

theorem embed_mem (x : Corner e) : x.val ∈ slab e F :=
  (mem_slab e _).mpr ((Subsemigroup.mem_corner_iff e.property.1).mp x.property).2

theorem embed_top : (⊤ : Submodule F (Corner e)).map (embed e F) = slab e F := by
  ext x
  constructor
  · rintro ⟨y,_,rfl⟩
    exact embed_mem e y
  exact fun h => ⟨project F e x,mem_top,(mem_slab e x).mp h⟩

theorem embed_inter (k : stabilizer ρ e) :
    (inter (localAction ρ e) k).map (embed e F) = slab e F ⊓ inter ρ k.val := by
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    refine ⟨embed_mem e y,fun b => ?_⟩
    have h : ρ k.val (b * e.val) * y.val = y.val * (b * e.val) :=
      congrArg Subtype.val (hy (project F e b))
    obtain ⟨hl,hr⟩ := (Subsemigroup.mem_corner_iff e.property.1).mp y.property
    rw [map_mul,fixes, mul_assoc,hl,← e.property.2.1 b,← mul_assoc,hr] at h
    exact h
  rintro ⟨h,hx⟩
  have hy : (project F e x).val = x := (mem_slab e _).mp h
  refine ⟨project F e x,fun y => Subtype.ext ?_,hy⟩
  change ρ k.val y.val * (project F e x).val = (project F e x).val * y.val
  rw [hy,hx y.val]

theorem mem_project (he : e.val ∈ J) (z : Corner e) :
    z ∈ J.map (project F e) ↔ z.val ∈ J := by
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact J.mul_mem hx he
  exact fun h => ⟨_,h,Subtype.ext ((Subsemigroup.mem_corner_iff e.property.1).mp z.property).2⟩

variable [Finite A]

theorem project_rank : finrank F (J.map (project F e)) ≤ finrank F J := by
  change finrank F (J.map (project F e)).toSubmodule ≤ _
  rw [Subalgebra.map_toSubmodule]
  exact Submodule.finrank_map_le _ _

theorem missing_corner (hp : J ≠ ⊤) (he : ∀ i : Label A, i.val ∈ J) :
    ∃ i : Label A, J.map (project F i) ≠ ⊤ := by
  by_contra! h
  apply hp
  apply top_unique
  intro z _
  obtain ⟨l,hl⟩ := label_sum (1 : A) (one_mul _) (by simp)
  have hx : ∀ i : Label A, z * i.val ∈ J := by
    intro i
    exact (mem_project J i (he i) (project F i z)).mp (by rw [h]; exact Algebra.mem_top)
  rw [← mul_one z,← hl]
  clear hl
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.map_cons,List.sum_cons,mul_add]
    exact J.add_mem (hx i) ih

theorem local_rank (z : Corner e) :
    finrank F (orbit (ρ.comp (stabilizer ρ e).subtype) z.val) ≤
      finrank F (orbit (localAction ρ e) z) := by
  refine le_trans (Submodule.finrank_mono ?_) (Submodule.finrank_map_le (embed e F) _)
  exact orbit_le _ _ fun g => ⟨_,mem_orbit _ z g,rfl⟩

end GI.Auxiliary.SingleExponential.Operators.Escape
