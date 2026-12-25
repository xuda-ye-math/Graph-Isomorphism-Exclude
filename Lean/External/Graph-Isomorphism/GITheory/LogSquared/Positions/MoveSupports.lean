module

public import GITheory.LogSquared.Positions.MovePreimage

@[expose] public section

/-!
# Images and support of arbitrary lifts of the blocks
-/

noncomputable section
namespace GI.LogSquared.Positions
open GI.Vector.Source Function Subgroup

namespace Movement
namespace Blocks
variable {Q I : Type} [Group Q] {D S : I → Type} [∀ i, Group (D i)] [∀ i, Group (S i)]
    (A : Blocks Q D S) [Fintype I]
variable {G : Type} [Group G] (π : G →* Q)

variable {B : Subgroup G} {i : I} (h : B.map π = (A.put i).range)
include h

theorem inside : B ≤ A.upper π := by
  apply map_le_iff_le_comap.mp
  rw [h,A.image]
  exact le_iSup (fun k => (A.put k).range) i

theorem pure : pureAt (A.joint π) i (B.subgroupOf (A.upper π)) := by
  classical
  intro j hj x hx
  obtain ⟨y,hy⟩ := h.le (mem_map_of_mem π (show x.val ∈ B from hx))
  change A.joint π x j = 1
  rw [A.eval π x i y hy.symm,Pi.mulSingle_eq_of_ne hj]

theorem detected [Nontrivial (S i)] :
    ¬ B.subgroupOf (A.upper π) ≤ (coord (A.joint π) i).ker := by
  classical
  intro hl
  obtain ⟨t,ht⟩ := exists_ne (1 : S i)
  obtain ⟨y,rfl⟩ := A.onto i t
  obtain ⟨x,hx,he⟩ := h.ge (show A.put i y ∈ (A.put i).range from ⟨y,rfl⟩)
  let u : A.upper π := ⟨x,A.inside π h hx⟩
  have h₁ : A.joint π u i = 1 := hl (show u ∈ B.subgroupOf (A.upper π) from hx)
  rw [A.eval π u i y he,Pi.mulSingle_eq_same] at h₁
  exact ht h₁

omit h in
theorem conj_map (L : Subgroup G) (g : G) :
    (L.map (MulAut.conj g).toMonoidHom).map π =
      (L.map π).map (MulAut.conj (π g)).toMonoidHom := by
  rw [map_map,map_map]
  congr 1
  ext x
  change π (g*x*g⁻¹) = π g * π x * (π g)⁻¹
  rw [map_mul,map_mul,map_inv]

def Rotates (q : Q) (σ : Equiv.Perm I) :=
  ∀ i, ((A.put i).range.map (MulAut.conj q).toMonoidHom) = (A.put (σ i)).range

omit h in
theorem normalizes {g : G} {σ : Equiv.Perm I} (hg : A.Rotates (π g) σ) :
    g ∈ Subgroup.normalizer (A.upper π : Set G) := by
  have hn : π g ∈ Subgroup.normalizer (A.product.range : Set Q) := by
    apply mem_normalizer_iff_map_conj_eq.mpr
    rw [A.image,Subgroup.map_iSup]
    refine Eq.trans (iSup_congr (fun k => hg k)) ?_
    exact σ.surjective.iSup_comp (fun k => (A.put k).range)
  intro x
  change π x ∈ A.product.range ↔ π (g*x*g⁻¹) ∈ A.product.range
  rw [map_mul,map_mul,map_inv]
  exact hn (π x)

end Blocks
end Movement

end GI.LogSquared.Positions
end

