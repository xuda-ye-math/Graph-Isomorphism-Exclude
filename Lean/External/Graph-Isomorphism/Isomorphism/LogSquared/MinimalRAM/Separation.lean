module

public import GITheory.Group.Services.Factors

@[expose] public section

/-! # Projection and separation without a direct-product isomorphism -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 4500

namespace GI.LogSquared.MinimalRAM

open scoped _root_.Classical



variable {G : Type} [Group G] {M : Subgroup G} [M.Normal] [Finite G]
    (hM : MinimalNormal M) (na : ¬ IsMulCommutative M)
include hM

theorem span (D : Subgroup M)
    (hd : ∀ K : Subgroup M, ∀ _ : K.Normal, MinimalNormal K → K ≤ D) :
    D = ⊤ := by
  by_contra ne
  have top : (⊤ : Subgroup M) ≠ ⊥ := by
    intro he
    apply hM.nontrivial
    apply bot_unique
    exact fun x hx => Subgroup.mem_bot.mpr (congrArg Subtype.val
      (Subgroup.mem_bot.mp (show (⟨x,hx⟩ : M) ∈ ⊥ from he ▸ Subgroup.mem_top _)))
  obtain ⟨K,hn,_,hk⟩ := exists_minimalNormal _ top
  apply hk.nontrivial
  apply bot_unique
  intro x hx
  have hc : x.val ∈ (D.map M.subtype).normalCore := by
    intro g
    let e := MulAut.conjNormal (H := M) g
    let hn' := hn.map e.toMonoidHom e.surjective
    exact ⟨e x,hd _ hn' (hk.map_equiv e) ⟨_,hx,rfl⟩,MulAut.conjNormal_apply g x⟩
  rw [hM.normalCore_eq_bot D ne,Subgroup.mem_bot] at hc
  exact Subgroup.mem_bot.mpr (Subtype.ext hc)

theorem projection {K : Subgroup M} [K.Normal] (hk : MinimalNormal K) (y : M) :
    ∃ a ∈ K, ∀ z ∈ K, y⁻¹ * z * y = a⁻¹ * z * a := by
  have eq := span hM (Subgroup.centralizer (K : Set M) ⊔ K) (by
    intro R hn hr
    by_cases e : R = K
    · exact e.le.trans le_sup_right
    · exact (hr.distinct_centralize hk e).trans le_sup_left)
  obtain ⟨u,hu,a,ha,rfl⟩ := Subgroup.mem_sup_of_normal_right.mp (eq.ge (Subgroup.mem_top y))
  refine ⟨a,ha,fun z hz => ?_⟩
  have he := Subgroup.mem_centralizer_iff.mp hu z hz
  rw [mul_inv_rev,mul_assoc,mul_assoc,← mul_assoc z,he]
  group

include na in
theorem separate (a b : M)
    (he : ∀ K : Subgroup M, ∀ _ : K.Normal, MinimalNormal K →
      ∀ z ∈ K, a⁻¹ * z * a = b⁻¹ * z * b) : a = b := by
  have t := span hM (Subgroup.centralizer ({a*b⁻¹} : Set M)) (by
    intro K hn hk z hz
    apply Subgroup.mem_centralizer_iff.mpr
    rintro _ rfl
    calc
      _ = a * (b⁻¹ * z * b) * b⁻¹ := by group
      _ = _ := by rw [← he K hn hk z hz]; group)
  have hc := Subgroup.centralizer_eq_top_iff_subset.mp t (Set.mem_singleton (a*b⁻¹))
  change a*b⁻¹ ∈ Subgroup.center M at hc
  rw [hM.center_eq_bot na,Subgroup.mem_bot,mul_inv_eq_one] at hc
  exact hc

end GI.LogSquared.MinimalRAM
end
