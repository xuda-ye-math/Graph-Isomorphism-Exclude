module

public import GITheory.LogSquared.Classical.PolarTail

@[expose] public section

/-!
# Index descent through pair stabilizers
-/

namespace GI.LogSquared.Classical.Polar
open scoped commutatorElement
open QuadraticMap Multiplicative

variable {G E : Type*} [Group G] [Group E]

open GI.Orthogonal
universe u
variable {F W : Type u} [Field F] [AddCommGroup W] [Module F W]
    {Q : QuadraticForm F W}

open Module GI.Height.OuterBudget.Quad GI.Simple.OuterOrder
variable [Finite W] [Finite F]

attribute [local instance] finiteAut

theorem quotient_size {B : Type*} [Group B] [Finite G]
    (j : G →* B) (U : Subgroup G) (V : Subgroup B) (hj : U.map j ≤ V)
    (cover : ∀ b : B, ∃ g, ∃ v ∈ V, j g = b * v) :
    V.index ≤ U.index := by
  classical
  choose f hf using cover
  rw [Subgroup.index_eq_card (H := U)]
  apply index_labels V (fun b => (↑(f b) : G ⧸ U))
  intro a b h
  obtain ⟨x,hx,he⟩ := hf a
  obtain ⟨y,hy,ht⟩ := hf b
  have hm : j ((f a)⁻¹ * f b) ∈ V := hj ⟨_,QuotientGroup.eq.mp h,rfl⟩
  rw [map_mul,map_inv,he,ht,mul_inv_rev,mul_assoc,← mul_assoc a⁻¹] at hm
  exact (V.mul_mem_cancel_right hy).mp ((V.mul_mem_cancel_left (V.inv_mem hx)).mp hm)

def into (Q : QuadraticForm F W) : omegaGroup Q →* group Q :=
  Subgroup.inclusion (Subgroup.commutator_le_self _)

omit [Finite F] [Finite W] in
theorem into_inj : Function.Injective (into Q) := Subgroup.inclusion_injective _

variable {N : Subgroup (omegaGroup Q)}

theorem peel (P : Plane Q) (hq : Q.polarBilin.Nondegenerate)
    (hd : 7 ≤ finrank F W) (hn : Erases N) :
    (N.map (into Q)).index ≤ ((N.comap (extend P)).map (into P.tail)).index := by
  apply quotient_size (fullExtend P)
  · rintro _ ⟨_,⟨a,ha,rfl⟩,rfl⟩
    exact ⟨extend P a,ha,rfl⟩
  intro b
  have hi := (mem_group Q (b⁻¹).val).mp (b⁻¹).property
  let D : Plane Q := ⟨(b⁻¹).val P.u,(b⁻¹).val P.v,(hi _).trans P.left,(hi _).trans P.right,
    by simp only [polar,← map_add,hi]; exact P.dual⟩
  obtain ⟨g,hg,hu,hv⟩ := pairs hq hd hn P D
  have he (x : W) (hx : g.val x = (b⁻¹).val x) : (b * into Q g).val x = x := by
    change b.val (g.val x) = x
    rw [hx]
    exact b.val.apply_symm_apply _
  obtain ⟨a,ha⟩ := axes P (b * into Q g) (he _ hu) (he _ hv)
  exact ⟨a,_,⟨g,hg,rfl⟩,ha⟩

end GI.LogSquared.Classical.Polar
