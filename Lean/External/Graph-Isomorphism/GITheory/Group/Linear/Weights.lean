module

public import GITheory.Group.Linear.Scalar
public import GITheory.Group.Linear.ClassTwo

@[expose] public section

/-!
# Separating the cosets of the center of a class-two subgroup

Conjugation by an element of E multiplies each representative by its
commutator in A. This remains valid on the corresponding subspace of
endomorphisms. Subtracting a scalar operator separates two representatives
of distinct cosets of A in E, without enlarging the base field.
-/

namespace GI.Linear.Core

open scoped commutatorElement

theorem distinguish {G : Type*} [Group G] {A E : Subgroup G} (h : Core A E)
    {g k : E} (hne : (g : E ⧸ A.subgroupOf E) ≠ (k : E ⧸ A.subgroupOf E)) :
    ∃ a ∈ E, ⁅a,g.val⁆ ≠ ⁅a,k.val⁆ := by
  by_contra! hall
  apply hne
  apply QuotientGroup.eq.mpr
  apply Subgroup.mem_subgroupOf.mpr
  apply h.center
  refine ⟨(g⁻¹*k).property,Subgroup.mem_centralizer_iff.mpr ?_⟩
  intro a ha
  change a * (g.val⁻¹ * k.val) = g.val⁻¹ * k.val * a
  calc
    _ = g.val⁻¹ * (⁅a,g.val⁆⁻¹ * ⁅a,k.val⁆) * k.val * a := by
      simp only [commutatorElement_def]
      group
    _ = _ := by rw [hall a ha]; group

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {H : Subgroup (V ≃ₗ[K] V)} {A E : Subgroup H}

def weight (g : E) : Submodule K (Module.End K V) where
  carrier := {u | ∀ a ∈ E, a.val.conj u = op H ⁅a,g.val⁆ * u}
  zero_mem' := by
    intro a _
    rw [map_zero,mul_zero]
  add_mem' := by
    intro x y hx hy a ha
    rw [map_add,hx _ ha,hy _ ha,mul_add]
  smul_mem' := by
    intro c x hx a ha
    rw [map_smul,hx _ ha,mul_smul_comm]

theorem conj_op (a g : H) : a.val.conj (op H g) = op H (a*g*a⁻¹) := rfl

theorem op_mem_weight (g : E) : op H g.val ∈ weight g := by
  intro a _
  rw [conj_op,← map_mul,commutatorElement_def,inv_mul_cancel_right]

variable (h : Core A E)
include h

theorem scalar_preserves {b : H} (hb : b ∈ A) (g : E)
    {u : Module.End K V} (hu : u ∈ weight g) : op H b * u ∈ weight g := by
  intro a ha
  have hc : a * b = b * a := Subgroup.mem_centralizer_iff.mp (h.central hb) a ha
  have hd := Subgroup.commutator_le.mp h.comm a ha g.val g.property
  have he : b * ⁅a,g.val⁆ = ⁅a,g.val⁆ * b :=
    Subgroup.mem_centralizer_iff.mp (h.central hd) b (h.le hb)
  have hm : a.val.conj (op H b * u) = a.val.conj (op H b) * a.val.conj u :=
    map_mul (LinearEquiv.conjAlgEquiv K a.val) _ _
  rw [hm,conj_op,hc,mul_inv_cancel_right,hu _ ha,← mul_assoc,← map_mul,he,map_mul,mul_assoc]

theorem separator [Finite V] [A.Normal] (hp : Primitive H)
    {g k : E} (hne : (g : E ⧸ A.subgroupOf E) ≠ (k : E ⧸ A.subgroupOf E)) :
    ∃ f : Module.End K (Module.End K V), (∀ l : E, ∀ u ∈ weight l, f u ∈ weight l) ∧
      (∀ u ∈ weight k, f u = 0) ∧ (∀ u ∈ weight g, f u = 0 → u = 0) := by
  obtain ⟨a,ha,hd⟩ := h.distinguish hne
  have hm (l : E) : ⁅a,l.val⁆ ∈ A := Subgroup.commutator_le.mp h.comm a ha _ l.property
  let f := a.val.conj.toLinearMap - LinearMap.mulLeft K (op H ⁅a,k.val⁆)
  have he (l : E) (u : Module.End K V) (hu : u ∈ weight l) :
      f u = op H ⁅a,l.val⁆ * u - op H ⁅a,k.val⁆ * u :=
    congrArg (fun x => x - op H ⁅a,k.val⁆ * u) (hu a ha)
  refine ⟨f,?_,?_,?_⟩
  · intro l u hu
    rw [he l _ hu]
    exact (weight l).sub_mem (h.scalar_preserves (hm l) l hu) (h.scalar_preserves (hm k) l hu)
  · intro u hu
    rw [he k _ hu,sub_self]
  · intro u hu hz
    have := h.abelian
    have hi := Scalar.difference A hp (hm g) (hm k) hd
    rw [he g _ hu,← sub_mul] at hz
    exact LinearMap.ext fun x => hi ((congrArg (fun v : Module.End K V => v x) hz).trans
      (map_zero _).symm)

end GI.Linear.Core
