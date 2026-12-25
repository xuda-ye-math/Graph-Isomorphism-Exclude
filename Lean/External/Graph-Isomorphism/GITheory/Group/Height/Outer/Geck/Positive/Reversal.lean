module

public import GITheory.Group.Height.Outer.Geck.Positive.Reach

@[expose] public section

/-!
# Reversal and separation for folded chambers

At maximum inversion count in the folded group, each simple root has
negative image. This places the ordinary longest Weyl element in the
folded subgroup. Two distinct diagram orbits can be separated by signs.
-/

namespace GI.Geck.Bruhat

open RootPairing

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N]
  {P : RootPairing ι ℤ M N} {b : P.Base} {e : ℕ} [Finite ι] [P.IsReduced]

theorem folded_longest (h : TwistedType b e) (D : Diagram b) :
    ∃ w : P.weylGroup, w ∈ folded D ∧
      ∀ i, b.IsPos (P.weylGroupToPerm w i) ↔ ¬b.IsPos i := by
  classical
  let _ : Finite P.weylGroup := Finite.of_injective _ (weylGroupToPerm_injective b)
  let _ := Fintype.ofFinite (folded D)
  obtain ⟨w, _, hw⟩ := Finset.univ.exists_max_image
    (fun v : folded D => inversions b v.val) Finset.univ_nonempty
  refine ⟨w, w.property, weyl_sign_reversal_iff b (weyl_all_neg b ?_)⟩
  intro i hi
  have hu := (folded D).mul_mem w.property (orbitReflection_mem D i)
  have hn : ¬b.IsPos (P.weylGroupToPerm (w.val * orbitReflection D i) i) := by
    rw [map_mul, Equiv.Perm.mul_apply, orbitReflection_self h, weyl_neg_iff]
    exact not_not.mpr hi
  have hl := inversions_orbit_lt h D i _ (folded_commutes h D hu) hn
  have he : orbitReflection D i * orbitReflection D i = 1 :=
    mul_eq_one_iff_inv_eq.mpr (orbitReflection_inv h D i)
  rw [mul_assoc, he, mul_one] at hl
  exact hl.not_ge (hw ⟨_, hu⟩ (Finset.mem_univ _))

theorem longest_mem_folded (h : TwistedType b e) (D : Diagram b)
    {w : P.weylGroup} (hw : ∀ i, b.IsPos i → ¬b.IsPos (P.weylGroupToPerm w i)) :
    w ∈ folded D := by
  obtain ⟨v, hv, hs⟩ := folded_longest h D
  rwa [weyl_longest_unique b hw (w := v) (fun i hi hp => (hs i).mp hp hi)]

theorem folded_orbit_iff (h : TwistedType b e) (D : Diagram b)
    {w : P.weylGroup} (hw : w ∈ folded D) (i j : ι) :
    P.weylGroupToPerm w j ∈ orbit D (P.weylGroupToPerm w i) ↔ j ∈ orbit D i := by
  rw [mem_orbit_iff, mem_orbit_iff]
  refine exists_congr fun n => ?_
  rw [← commutes_pow D w (folded_commutes h D hw), (P.weylGroupToPerm w).injective.eq_iff]

theorem separate_orbits (h : TwistedType b e) (D : Diagram b) {i j : ι}
    (hne : orb D i ≠ orb D j) :
    ∃ w : P.weylGroup, w ∈ folded D ∧ b.IsPos (P.weylGroupToPerm w i) ∧
      ¬b.IsPos (P.weylGroupToPerm w j) := by
  obtain ⟨k, v, hv, he⟩ := exists_folded_preimage h D j
  have hv' := (folded D).inv_mem hv
  have hk : P.weylGroupToPerm v⁻¹ j = k := by
    rw [← he, ← Equiv.Perm.mul_apply, ← map_mul, inv_mul_cancel, map_one]
    rfl
  have hm : P.weylGroupToPerm v⁻¹ i ∉ orbit D k := by
    rw [← hk, folded_orbit_iff h D hv', ← orb_eq_iff]
    exact hne
  by_cases hi : b.IsPos (P.weylGroupToPerm v⁻¹ i)
  · refine ⟨orbitReflection D k * v⁻¹, (folded D).mul_mem (orbitReflection_mem D k) hv', ?_⟩
    rw [map_mul, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hk, orbitReflection_self h]
    exact ⟨orbitReflection_isPos h D k hi hm, not_isPos_reflect_self k⟩
  · obtain ⟨w, hw, hs⟩ := folded_longest h D
    refine ⟨w * v⁻¹, (folded D).mul_mem hw hv', ?_⟩
    rw [map_mul, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hk, hs, hs]
    exact ⟨hi, not_not.mpr (Base.isPos_of_mem_support k.property)⟩

end GI.Geck.Bruhat
