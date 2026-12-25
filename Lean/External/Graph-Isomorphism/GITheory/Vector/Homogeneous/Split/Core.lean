module

public import GITheory.Vector.Homogeneous.Split.Joint

@[expose] public section

/-!
# The kernel of the block action

The intersection with the original top kernel consists of elements
which fix every block. Its local image is a normal subgroup of the
child kernel, and both groups are sections of the original kernel.
-/

noncomputable section
namespace GI.Vector.Homogeneous.Split

open GI.FiniteAlgebra GI.Abelian Module

variable {F G V I : Type} [Field F] [Group G] [AddCommGroup V] [Module F V]
    {ρ : LinearRight F G V} {K : Subgroup G}

namespace System

variable (S : System ρ K I) {Q : Type} [Group Q] (p : Types.Projection K Q) (i : I)

abbrev core : Subgroup G := K ⊓ S.τ.toPerm.ker

theorem core_fixed {g : G} (hg : g ∈ S.core) : S.τ.act i g = i := by
  rw [← RightAction.inv_toPerm_apply,MonoidHom.mem_ker.mp hg.2,inv_one,Equiv.Perm.one_apply]

def coreToKi : S.core →* S.Ki i :=
  (Subgroup.inclusion (show S.core ≤ K from inf_le_left)).codRestrict _ (fun u =>
    S.core_fixed i u.property)

def project : S.core →* S.J p i :=
  (S.kernelMap p i).comp (S.coreToKi i)

abbrev R : Subgroup (S.J p i) := (S.project p i).range

theorem R_section : IsSection K (S.R p i) :=
  (S.kernel_section p i).trans ⟨S.R p i,MonoidHom.id _,Function.surjective_id⟩

theorem kernel_fix (k : S.Ki i) :
    S.kernelMap p i k = 1 ↔ ∀ x ∈ S.W i, ρ.act k.val.val x = x := by
  rw [S.kernel_one]
  constructor
  · intro h x hx
    exact (S.localLinear_kernel p i k ⟨x,hx⟩).symm.trans (congrArg Subtype.val (h _))
  intro h x
  exact Subtype.ext ((S.localLinear_kernel p i k x).trans (h _ x.property))

theorem project_fix (u : S.core) :
    S.project p i u = 1 ↔ ∀ x ∈ S.W i, ρ.act u.val x = x :=
  S.kernel_fix p i _

instance normal_R [K.Normal] : (S.R p i).Normal where
  conj_mem := by
    rintro _ ⟨u,rfl⟩ y
    obtain ⟨k,rfl⟩ := S.kernelMap_onto p i y
    refine ⟨MulAut.conjNormal k.val.val u,?_⟩
    change S.kernelMap p i _ = S.kernelMap p i k *
      S.kernelMap p i (S.coreToKi i u) * (S.kernelMap p i k)⁻¹
    rw [← map_mul,← map_inv,← map_mul]
    rfl

end System
end GI.Vector.Homogeneous.Split
