module

public import GITheory.Group.Height.Outer.Geck.Diagram.Quotient.Basic

@[expose] public section

/-!
# The fixed group is a product of the root subgroup and the torus

The torus normalizes each root subgroup. Bruhat cells and the
decomposition of each representative therefore give a normal
subgroup with abelian quotient.
-/

namespace GI.Geck.Bruhat.Datum

open Subgroup

variable {G ι : Type*} [Group G] (D : Datum G ι) (h : D.ActionLaws)
  {F : Subgroup G} (fixed : D.Fixed F)

include h

theorem H_normalizes_roots : D.H ≤ normalizer D.roots := by
  intro d hd
  apply mem_normalizer_iff_map_conj_eq.mpr
  have ha (i : ι) : conjSub d (D.X i) = D.X i :=
    conjSub_eq_self (D.forgetSimple.H_normalizes_X (D.laws_of_action h) i hd)
  change conjSub d D.roots = D.roots
  simp only [roots,conjSub_iSup,ha]

include fixed

theorem fixed_eq_sup : F = D.roots ⊔ D.H := by
  refine le_antisymm ?_ (sup_le (D.roots_le fixed) (h.H_le.trans fixed.N_le))
  intro x hx
  obtain ⟨u,hu,n,hn,v,hv,rfl⟩ := fixed.cells x hx
  obtain ⟨r,hr,d,hd,rfl⟩ := fixed.representatives n hn
  exact mul_mem (mul_mem (mem_sup_left (D.U_le_roots hu))
    (mul_mem (mem_sup_left hr) (mem_sup_right hd))) (mem_sup_left (D.U_le_roots hv))

theorem fixed_product {x : G} (hx : x ∈ F) :
    ∃ r ∈ D.roots, ∃ d ∈ D.H, x = r*d := by
  change x ∈ (F : Set G) at hx
  rw [D.fixed_eq_sup h fixed,coe_mul_of_right_le_normalizer_left _ _ (D.H_normalizes_roots h)] at hx
  obtain ⟨r,hr,d,hd,he⟩ := hx
  exact ⟨r,hr,d,hd,he.symm⟩

theorem fixed_normalizes_roots : F ≤ normalizer D.roots := by
  rw [D.fixed_eq_sup h fixed]
  exact sup_le D.roots.le_normalizer (D.H_normalizes_roots h)

theorem derived_le_roots [IsMulCommutative D.H] : ⁅F,F⁆ ≤ D.roots := by
  have : (D.roots.subgroupOf F).Normal :=
    normal_subgroupOf_of_le_normalizer (D.fixed_normalizes_roots h fixed)
  have he : D.roots.subgroupOf F ⊔ D.H.subgroupOf F = ⊤ := by
    rw [← subgroupOf_sup (D.roots_le fixed) (h.H_le.trans fixed.N_le),
      ← D.fixed_eq_sup h fixed,subgroupOf_self]
  have hm := map_mono (f := F.subtype)
    (Subgroup.Normal.commutator_le_of_self_sup_commutative_eq_top he)
  rwa [commutator_def,Subgroup.map_commutator,Subgroup.map_top,range_subtype,
    map_subgroupOf_eq_of_le (D.roots_le fixed)] at hm

end GI.Geck.Bruhat.Datum
