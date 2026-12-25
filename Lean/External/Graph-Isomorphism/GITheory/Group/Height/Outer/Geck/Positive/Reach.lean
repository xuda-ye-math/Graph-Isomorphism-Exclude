module

public import GITheory.Group.Height.Outer.Geck.Positive.Descent

@[expose] public section

/-!
# Reaching all roots by the folded Weyl group

Positive roots descend by the height drop of a whole simple orbit.
For negative roots, the corresponding orbit product reverses the
initial simple root before applying the positive-root transporter.
-/

namespace GI.Geck.Bruhat

open RootPairing

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N]
  {P : RootPairing ι ℤ M N} {b : P.Base} {e : ℕ} [Finite ι] [P.IsReduced]

theorem folded_preimage_pos (h : TwistedType b e) (D : Diagram b) (j : ι) (hj : b.IsPos j) :
    ∃ (i : b.support) (w : P.weylGroup), w ∈ folded D ∧ P.weylGroupToPerm w i = j := by
  induction hn : (b.height j).toNat using Nat.strong_induction_on generalizing j with
  | ind n ih =>
    by_cases hs : j ∈ b.support
    · exact ⟨⟨j, hs⟩, 1, Subgroup.one_mem _, by rw [map_one]; rfl⟩
    obtain ⟨k, hk⟩ := positive_orbit h D hj
    have hm : j ∉ orbit D k := fun ht => hs (orbit_support D k.property ht)
    have hp := orbitReflection_isPos h D k hj hm
    have hl : (b.height (P.weylGroupToPerm (orbitReflection D k) j)).toNat < n := by
      rw [orbitReflection_height h D k]
      change 0 < b.height j at hj
      omega
    obtain ⟨i, w, hw, he⟩ := ih _ hl _ hp rfl
    refine ⟨i, (orbitReflection D k)⁻¹ * w,
      (folded D).mul_mem ((folded D).inv_mem (orbitReflection_mem D k)) hw, ?_⟩
    rw [map_mul, Equiv.Perm.mul_apply, he, ← Equiv.Perm.mul_apply, ← map_mul,
      inv_mul_cancel, map_one]
    rfl

theorem exists_folded_preimage (h : TwistedType b e) (D : Diagram b) (j : ι) :
    ∃ (i : b.support) (w : P.weylGroup), w ∈ folded D ∧ P.weylGroupToPerm w i = j := by
  rcases Base.IsPos.or_neg b j with hj | hj
  · exact folded_preimage_pos h D j hj
  · obtain ⟨i, w, hw, he⟩ := folded_preimage_pos h D (P.reflectionPerm j j) hj
    refine ⟨i, w * orbitReflection D i, (folded D).mul_mem hw (orbitReflection_mem D i), ?_⟩
    apply P.root.injective
    rw [map_mul, Equiv.Perm.mul_apply, orbitReflection_self h, ← P.weylGroup_apply_root,
      P.root_reflectionPerm, P.reflection_apply_self, smul_neg, P.weylGroup_apply_root, he,
      P.root_reflectionPerm, P.reflection_apply_self, neg_neg]

end GI.Geck.Bruhat
