module

public import GITheory.Group.Height.Outer.Ree.Kernel.Torus

@[expose] public section

/-!
# A three-layer unipotent subgroup

Suppose that the bottom layer Z is the center of U, and that an
abelian subgroup V between Z and U satisfies [U,V] ≤ Z. If an
automorphism fixes Z and acts trivially on U/V, the commutator
pairing forces it to act trivially on V/Z as well.
-/

namespace GI.Height.OuterBudget.Opposite
open scoped commutatorElement

variable {G : Type*} [Group G] {U V Z H : Subgroup G}

/-- The bracket detects the discrepancy on the middle layer. -/
theorem middle_layer [IsMulCommutative V] (hv : V ≤ U)
    (bracket : ⁅U,V⁆ ≤ Z)
    (center : ∀ z ∈ V, (∀ x ∈ U, x * z = z * x) → z ∈ Z)
    (a : MulAut G) (fix : ∀ z ∈ Z, a z = z)
    (lift : ∀ x ∈ U, ∃ v ∈ V, a x = x * v)
    (y : G) (hy : y ∈ V) : ∃ z ∈ Z, a y = y * z := by
  obtain ⟨z,hz,he⟩ := lift y (hv hy)
  refine ⟨z,center z hz ?_,he⟩
  intro x hx
  obtain ⟨v,hv,hf⟩ := lift x hx
  have hc := fix _ (bracket (Subgroup.commutator_mem_commutator hx hy))
  have hcz : ⁅v,y*z⁆ = 1 :=
    commutatorElement_eq_one_iff_mul_comm.mpr (setLike_mul_comm hv (V.mul_mem hy hz))
  rw [map_commutatorElement,hf,he,commutatorElement_mul_left_eq_conj_mul,hcz,
    mul_one,mul_inv_cancel,one_mul,commutatorElement_mul_right_eq_mul_conj,
    mul_inv_eq_iff_eq_mul] at hc
  exact commutatorElement_eq_one_iff_mul_comm.mp (mul_left_cancel (hc.trans (mul_one _).symm))

/-- Detection by equal powers and the bracket suffices for a uniform derived bound. -/
theorem three_layer_kernel [IsCyclic H] [IsMulCommutative V] [IsMulCommutative Z]
    {m : ℕ} (hz : Z ≤ V) (hv : V ≤ U) (bracket : ⁅U,V⁆ ≤ Z)
    (center : ∀ z ∈ V, (∀ x ∈ U, x * z = z * x) → z ∈ Z)
    (powers : ∀ z, z ∈ Z ↔ ∃ x ∈ U, x ^ m = z)
    (orbit : ∀ x ∈ Z, ∀ y ∈ Z, x ≠ 1 → y ≠ 1 → ∃ t ∈ H, t * x = y * t)
    (detect : ∀ x ∈ U, ∀ y ∈ U, x ^ m = y ^ m → ∃ v ∈ V, y = x * v)
    (c : pair U H) (hc : c ∈ Subgroup.derivedSeries (pair U H) 4) : ∀ x ∈ U, c.val x = x := by
  have fix := power_orbit powers orbit
  have lift (a : pair U H) (ha : a ∈ Subgroup.derivedSeries (pair U H) 2)
      (x : G) (hx : x ∈ U) : ∃ v ∈ V, a.val x = x * v :=
    detect _ hx _ (left_mem a hx)
      ((fix _ ha _ ((powers _).mpr ⟨x,hx,rfl⟩)).symm.trans (map_pow a.val x m))
  have mid := abelian_step hz fix (fun a ha =>
    middle_layer hv bracket center a.val (fix a ha) (lift a ha))
  exact abelian_step hv mid
    (fun a ha => lift a (Subgroup.derivedSeries_antitone _ (by decide : 2 ≤ 3) ha)) c hc

end GI.Height.OuterBudget.Opposite
