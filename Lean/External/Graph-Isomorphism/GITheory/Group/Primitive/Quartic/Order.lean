module

public import GITheory.Group.Primitive.Quartic.Power
public import GITheory.Group.Abelian.PrimitiveOrder
public import GITheory.Group.Simple.Transitive

@[expose] public section

/-!
# Primitive image orders for the localized Luks recursion

The binary logarithm is taken at the ambient degree. The same exponent
therefore works for every primitive action of every subgroup that the
recursion encounters, as long as its degree stays within this bound.
Only nonabelian simple sections need to embed in the symmetric group
of degree `d`.
-/

namespace GI.Quartic

open Equiv Simple

/-- Uniform exponent for primitive images of degree at most `n`. -/
def primitiveExponent (d n : ℕ) : ℕ := 9409 * d^2 + Nat.log 2 n + 1

variable {d n : ℕ}

/-- The centralizer of a transitive normal subgroup acts freely. Its
order therefore contributes just one power of the action degree. -/
theorem transitive_order {G X A : Type*} [Group G] [Group A] [Finite X]
    {ρ : RightAction G X} {M : Subgroup G} [M.Normal]
    (hf : Function.Injective ρ.toPerm) (ht : (ρ.comap M.subtype).Transitive)
    (x : X) (e : M ≃* A) :
    Nat.card G ≤ Nat.card (conjugation e).range * Nat.card X := by
  have hfree := RightAction.free_centralizer hf ht x
  rw [Subgroup.card_eq_card_quotient_mul_card_subgroup (conjugation e).ker,
    Nat.card_congr (QuotientGroup.quotientKerEquivRange (conjugation e)).toEquiv,
    conjugation_kernel]
  exact Nat.mul_le_mul_left _ (Nat.card_le_card_of_injective (fun g => ρ.act x g.val)
    (fun g k he => Subtype.ext (hfree.unique g.property k.property he)))

/-- The affine case uses a short generating list. In the other case a
minimal normal subgroup is a direct power, and the simple factor is a
nonabelian section of the original group. -/
theorem faithful_order {G X : Type} [Group G] [Finite X] {ρ : RightAction G X}
    (hp : ρ.Primitive) (hf : Function.Injective ρ.toPerm)
    (h : Gamma d G) (hn : Nat.card X ≤ n) :
    Nat.card G ≤ Nat.card X ^ primitiveExponent d n := by
  have := h.1
  have := hp.nontrivial
  rcases subsingleton_or_nontrivial G with hs | hg
  · rw [Nat.card_unique]
    exact Nat.one_le_pow _ _ Nat.card_pos
  obtain ⟨M,_,_,hm⟩ := exists_minimalNormal (⊤ : Subgroup G) top_ne_bot
  have ht := hp.normal_transitive hf M hm.nontrivial
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  rw [primitiveExponent,pow_succ]
  by_cases ha : IsMulCommutative M
  · refine (transitive_order hf ht x (MulEquiv.refl M)).trans (Nat.mul_le_mul_right _ ?_)
    refine (Subgroup.card_le_card_group _).trans ((automorphism_count M).trans ?_)
    rw [hp.abelian_card hf hm.nontrivial]
    exact Nat.pow_le_pow_right Nat.card_pos
      ((Nat.log_mono_right hn).trans (Nat.le_add_left _ _))
  obtain ⟨T,_,_,_,_,I,_,⟨i⟩,⟨e⟩⟩ := hm.power ha
  let p : M →* T := (Pi.evalMonoidHom _ i).comp e.toMonoidHom
  have hs : Function.Surjective p := fun t => ⟨e.symm (fun _ => t),by simp [p]⟩
  have hd := h.2 T ⟨M,p,hs⟩ (hm.quotient_nonabelian ha p hs)
  have hw := (transitive_product (powerAction ρ e) (power_transitive e ht)
    (power_faithful e hf) x).1
  exact (transitive_order hf ht x e).trans
    (Nat.mul_le_mul_right _ (power_automorphisms _ hd hw hn))

/-- An arbitrary kernel is allowed. The estimate concerns only the
permutation image. -/
theorem primitive_image_order {G : Type*} [Group G] {X : Type} [Finite X] [Nontrivial X]
    (φ : G →* Perm X) (h : Gamma d G) (hn : Nat.card X ≤ n)
    (hp : MulAction.IsPreprimitive φ.range X) :
    Nat.card φ.range ≤ Nat.card X ^ primitiveExponent d n := by
  have hg := Gamma.of_surjective φ.rangeRestrict φ.rangeRestrict_surjective h
  apply faithful_order (primitive_of_preprimitive hp) _ hg hn
  rw [RightAction.toPerm_ofPerm]
  exact φ.range.subtype_injective

/-- The local order hypothesis for a permutation group of degree `n`,
uniform over all subgroups and all primitive images of degree at most `n`. -/
theorem primitive_order {G₀ : Subgroup (Perm (Fin n))} (h : Gamma d G₀) :
    ∀ H : Subgroup (Perm (Fin n)), H ≤ G₀ →
      ∀ (k : ℕ) (φ : H →* Perm (Fin k)), 2 ≤ k → k ≤ n →
        MulAction.IsPreprimitive φ.range (Fin k) →
        Nat.card φ.range ≤ k ^ primitiveExponent d n := by
  intro H hH k φ hk hkn hp
  have : Nontrivial (Fin k) := Fin.nontrivial_iff_two_le.mpr hk
  have hh := Gamma.of_injective (Subgroup.inclusion hH) (Subgroup.inclusion_injective hH) h
  have hn : Nat.card (Fin k) ≤ n := by rwa [Nat.card_fin]
  simpa only [Nat.card_fin] using primitive_image_order φ hh hn hp

end GI.Quartic
