module

public import GITheory.Group.Linear.Blocks

@[expose] public section

/-!
# Irreducible action on each summand

An invariant subspace of one summand cuts out a subspace of the original
module by imposing the same projection condition after every group element.
The latter is invariant under the full group.
-/

namespace GI.Linear.Blocks

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {H : Subgroup (V ≃ₗ[K] V)} {t : ℕ} (B : Blocks H t) (i : Fin t)

def fixer : Subgroup H where
  carrier := {g | B.perm g i = i}
  one_mem' := by change B.perm 1 i = i; rw [map_one]; rfl
  mul_mem' := by
    intro g h hg hh
    change B.perm (g*h) i = i
    rw [map_mul,Equiv.Perm.mul_apply, show B.perm h i = i from hh]
    exact hg
  inv_mem' := by
    intro g hg
    change B.perm g⁻¹ i = i
    rw [map_inv]
    exact Equiv.Perm.inv_eq_iff_eq.mpr (Eq.symm hg)

theorem preserves (g : B.fixer i) (x : B.space i) :
    g.val.val x.val ∈ B.space i := by
  have hm := B.move g.val i x
  rw [show B.perm g.val i = i from g.property] at hm
  exact hm

def localEquiv (g : B.fixer i) : B.space i ≃ₗ[K] B.space i where
  toFun x := ⟨_,B.preserves i g x⟩
  invFun x := ⟨_,B.preserves i g⁻¹ x⟩
  left_inv x := Subtype.ext (g.val.val.symm_apply_apply x.val)
  right_inv x := Subtype.ext (g.val.val.apply_symm_apply x.val)
  map_add' x y := Subtype.ext (map_add g.val.val x.val y.val)
  map_smul' a x := Subtype.ext (map_smul g.val.val a x.val)

def restrict : B.fixer i →* (B.space i ≃ₗ[K] B.space i) where
  toFun := B.localEquiv i
  map_one' := LinearEquiv.ext fun _ => rfl
  map_mul' _ _ := LinearEquiv.ext fun _ => rfl

theorem irreducible (h : Irreducible H.subtype) : Irreducible (B.restrict i) := by
  refine ⟨B.nontrivial i,?_⟩
  intro W hw
  let Q := ⨅ g : H, W.comap ((B.project i).comp g.val.toLinearMap)
  have memQ (x : V) : x ∈ Q ↔ ∀ g : H, B.project i (g.val x) ∈ W := by
    simp only [Q,Submodule.mem_iInf,Submodule.mem_comap,LinearMap.comp_apply,
      LinearEquiv.coe_toLinearMap]
  have hi : ∀ g : H, ∀ x ∈ Q, H.subtype g x ∈ Q := by
    intro g x hx
    exact (memQ _).mpr fun a => (memQ x).mp hx (a*g)
  rcases h.invariant Q hi with hq | hq
  · left
    apply W.eq_bot_iff.mpr
    intro x hx
    have hmem : x.val ∈ Q := by
      apply (memQ _).mpr
      intro g
      by_cases he : B.perm g i = i
      · let f : B.fixer i := ⟨g,he⟩
        change B.project i (B.restrict i f x).val ∈ W
        rw [B.project_self]
        exact hw f x hx
      · rw [B.project_other (Ne.symm he) ⟨g.val x.val,B.move g i x⟩]
        exact W.zero_mem
    rw [hq,Submodule.mem_bot] at hmem
    exact Subtype.ext hmem
  · right
    apply Submodule.eq_top_iff'.mpr
    intro x
    have hx := (memQ x.val).mp (by rw [hq]; exact Submodule.mem_top) 1
    change B.project i x.val ∈ W at hx
    rwa [B.project_self] at hx

end GI.Linear.Blocks
