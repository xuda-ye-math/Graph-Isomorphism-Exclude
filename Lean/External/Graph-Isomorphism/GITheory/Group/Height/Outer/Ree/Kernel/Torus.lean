module

public import GITheory.Group.Height.Outer.Ree.Kernel.Layer

@[expose] public section

/-!
# A cyclic torus transitive on a layer

The first derived subgroup fixes a preserved cyclic torus pointwise.
On a single orbit each of its elements therefore acts by a torus
translation. These actions commute, so the second derived subgroup
fixes the orbit pointwise. A layer made up of powers is automatically
preserved by every automorphism preserving the original subgroup.
-/

namespace GI.Height.OuterBudget.Opposite

variable {G : Type*} [Group G] {A : Subgroup (MulAut G)} {U H Z : Subgroup G}

theorem left_mem (a : pair U H) {x : G} (hx : x ∈ U) : a.val x ∈ U := by
  have h : a.val x ∈ U.map a.val.toMonoidHom := ⟨x,hx,rfl⟩
  rwa [((mem_pair _ _ _).mp a.property).1] at h

/-- The ambient orbits need only be transitive away from the identity. -/
theorem cyclic_orbit [IsCyclic H] {S : Set G}
    (torus : ∀ a : A, H.map a.val.toMonoidHom = H)
    (stable : ∀ a : A, ∀ x ∈ S, a.val x ∈ S)
    (orbit : ∀ x ∈ S, ∀ y ∈ S, x ≠ 1 → y ≠ 1 → ∃ t ∈ H, t * x = y * t)
    (c : A) (hc : c ∈ Subgroup.derivedSeries A 2) : ∀ x ∈ S, c.val x = x := by
  have : IsMulCommutative H := IsCyclic.isMulCommutative
  refine fixed_next (d := 1) (fun a _ => stable a) ?_ c hc
  intro a ha b hb x hx
  by_cases h : x = 1
  · simp only [h,map_one]
  have move (f : A) : ∃ t ∈ H, f.val x = t * x * t⁻¹ := by
    have he : f.val x ≠ 1 := fun he => h (f.val.injective (he.trans f.val.map_one.symm))
    obtain ⟨t,ht,heq⟩ := orbit x hx _ (stable f x hx) h he
    exact ⟨t,ht,(mul_inv_eq_iff_eq_mul.mpr heq).symm⟩
  obtain ⟨t,ht,he⟩ := move a
  obtain ⟨s,hs,hf⟩ := move b
  have h₁ := commutator_fixes A H torus a ha s hs
  have h₂ := commutator_fixes A H torus b hb t ht
  rw [hf,map_mul,map_mul,map_inv,h₁,he,map_mul,map_mul,map_inv,h₂,hf]
  change MulAut.conj s (MulAut.conj t x) = MulAut.conj t (MulAut.conj s x)
  rw [← MulAut.mul_apply,← MulAut.mul_apply,← map_mul,← map_mul,setLike_mul_comm hs ht]

variable {m : ℕ}

theorem power_orbit [IsCyclic H]
    (powers : ∀ z, z ∈ Z ↔ ∃ x ∈ U, x ^ m = z)
    (orbit : ∀ x ∈ Z, ∀ y ∈ Z, x ≠ 1 → y ≠ 1 → ∃ t ∈ H, t * x = y * t)
    (c : pair U H) (hc : c ∈ Subgroup.derivedSeries (pair U H) 2) : ∀ z ∈ Z, c.val z = z := by
  refine cyclic_orbit (S := (Z : Set G)) (fun a => ((mem_pair _ _ _).mp a.property).2)
    ?_ orbit c hc
  intro a z hz
  obtain ⟨x,hx,rfl⟩ := (powers z).mp hz
  exact (powers _).mpr ⟨_,left_mem a hx,(map_pow a.val x m).symm⟩

/-- Two layers suffice if equal powers identify the same coset of Z. -/
theorem power_kernel [IsCyclic H] [IsMulCommutative Z] (hz : Z ≤ U)
    (powers : ∀ z, z ∈ Z ↔ ∃ x ∈ U, x ^ m = z)
    (orbit : ∀ x ∈ Z, ∀ y ∈ Z, x ≠ 1 → y ≠ 1 → ∃ t ∈ H, t * x = y * t)
    (detect : ∀ x ∈ U, ∀ y ∈ U, x ^ m = y ^ m → ∃ z ∈ Z, y = x * z)
    (c : pair U H) (hc : c ∈ Subgroup.derivedSeries (pair U H) 3) : ∀ x ∈ U, c.val x = x := by
  have fix := power_orbit powers orbit
  refine abelian_step hz fix ?_ c hc
  intro a ha x hx
  exact detect _ hx _ (left_mem a hx)
    ((fix _ ha _ ((powers _).mpr ⟨x,hx,rfl⟩)).symm.trans (map_pow a.val x m))

end GI.Height.OuterBudget.Opposite
