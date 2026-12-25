module

public import GITheory.Auxiliary.SingleExponential.Coloring.Orbit

@[expose] public section

/-!
# Separating tuples of signs by one subset

The two-element group admits a direct elimination argument. To impose a
new kernel condition, use both the old subset and its extension by that
coordinate. Matching the two products separately is enough to match the
old product inside the new kernel. Induction produces one element matching
every sign simultaneously.
-/

namespace GI.Auxiliary.SingleExponential.Coloring

variable {G I : Type*} [Group G] {K : Subgroup G} {g : G}

theorem two_signs (a b : G →* ℤˣ) (hg : a g = 1)
    (hb : ∃ k ∈ K, b k = b g) (hab : ∃ k ∈ K, a k * b k = a g * b g) :
    ∃ k ∈ K ⊓ a.ker, b k = b g := by
  by_cases he : b g = 1
  · exact ⟨1,Subgroup.one_mem _,(map_one _).trans he.symm⟩
  obtain ⟨k,hk,hkg⟩ := hb
  by_cases hka : a k = 1
  · exact ⟨k,⟨hk,hka⟩,hkg⟩
  obtain ⟨l,hl,hlg⟩ := hab
  rw [hg,one_mul] at hlg
  by_cases hla : a l = 1
  · rw [hla,one_mul] at hlg
    exact ⟨l,⟨hl,hla⟩,hlg⟩
  have hkl := ((Int.units_eq_one_or (a k)).resolve_left hka).trans
    ((Int.units_eq_one_or (a l)).resolve_left hla).symm
  have hbl : b l = 1 := by
    apply mul_left_cancel (a := a l)
    rw [hlg,mul_one,(Int.units_eq_one_or _).resolve_left he,(Int.units_eq_one_or _).resolve_left hla]
  refine ⟨k*l⁻¹,⟨K.mul_mem hk (K.inv_mem hl),MonoidHom.mem_ker.mpr ?_⟩,?_⟩
  · rw [map_mul,map_inv,hkl,mul_inv_cancel]
  rw [map_mul,map_inv,hbl,hkg,inv_one,mul_one]

theorem match_all (χ : I → G →* ℤˣ) (s : Finset I)
    (h : ∀ t ⊆ s, ∃ k ∈ K, (∏ i ∈ t, χ i) k = (∏ i ∈ t, χ i) g) :
    ∃ k ∈ K, ∀ i ∈ s, χ i k = χ i g := by
  classical
  induction s using Finset.induction_on generalizing K g with
  | empty => exact ⟨1,K.one_mem,by simp⟩
  | @insert i s hi ih =>
    obtain ⟨k,hk,he⟩ := h {i} (by simp)
    rw [Finset.prod_singleton] at he
    let u := k⁻¹*g
    have hu : χ i u = 1 := by rw [show u = _ from rfl,map_mul,map_inv,he,inv_mul_cancel]
    have hm (t : Finset I) (ht : t ⊆ insert i s) :
        ∃ l ∈ K, (∏ j ∈ t, χ j) l = (∏ j ∈ t, χ j) u := by
      obtain ⟨l,hl,el⟩ := h t ht
      exact ⟨k⁻¹*l,K.mul_mem (K.inv_mem hk) hl,by unfold u; rw [map_mul,map_mul,el]⟩
    obtain ⟨l,⟨hl,hl'⟩,he'⟩ := ih (K := K ⊓ (χ i).ker) (g := u) (by
      intro t ht
      apply two_signs _ _ hu (hm t (ht.trans (Finset.subset_insert _ _)))
      obtain ⟨v,hv,ev⟩ := hm (insert i t) (Finset.insert_subset_insert i ht)
      rw [Finset.prod_insert (fun h => hi (ht h))] at ev
      exact ⟨v,hv,ev⟩)
    refine ⟨k*l,K.mul_mem hk hl,fun j hj => ?_⟩
    rcases Finset.mem_insert.mp hj with rfl | hj
    · rw [map_mul,MonoidHom.mem_ker.mp hl',mul_one,he]
    rw [map_mul,he' j hj,← map_mul,show k*u = g from mul_inv_cancel_left _ _]

end GI.Auxiliary.SingleExponential.Coloring
