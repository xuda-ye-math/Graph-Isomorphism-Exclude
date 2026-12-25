module

public import GITheory.LogSquared.Exceptional.FoldWalls

@[expose] public section

/-!
# Generating the folded group from the two signs of the simple root orbits
-/

noncomputable section
namespace GI.LogSquared.Exceptional
open Subgroup GI.Geck.Bruhat GI.Height.OuterBudget.Opposite

namespace Fold
open GI.Geck RootPairing
variable {ι : Type} {M N : Type*} [AddCommGroup M] [AddCommGroup N]
    {P : RootPairing ι ℤ M N} [Fintype ι] [P.IsReduced] {b : P.Base}
    {K : Type} [Field K] [Finite K] {e : ℕ}
    (h : TwistedType b e) (D : Diagram b) (τ : RingAut K)

variable (L : Subgroup (Rep b K))
    (hl : ∀ i : b.support, ∀ s : Bool, (foldedDatum D τ).X (orb D (source i s)) ≤ L)
include h hl

theorem representative (w : P.weylGroup) (hw : w ∈ folded D) :
    ∃ n : fixedN D τ, n.val ∈ L ∧ fixedWeyl D τ n = w := by
  induction hw using Subgroup.closure_induction with
  | mem w hw =>
    obtain ⟨i,rfl⟩ := hw
    exact ⟨⟨orbitWeyl D K i, orbitWeyl_monomial D K i, orbitWeyl_fixed h D τ i⟩,
      orbitWeyl_mem h D τ i L (fun s x => hl i s (simpleOrbit_block h D τ i s x)),
      orbitWeyl_projection D K i⟩
  | one => exact ⟨1,L.one_mem,map_one _⟩
  | mul u v _ _ hu hv =>
    obtain ⟨n,hn,rfl⟩ := hu
    obtain ⟨m,hm,rfl⟩ := hv
    exact ⟨n*m,L.mul_mem hn hm,map_mul _ _ _⟩
  | inv u _ hu =>
    obtain ⟨n,hn,rfl⟩ := hu
    exact ⟨n⁻¹,L.inv_mem hn,map_inv _ _⟩

theorem all_blocks : (foldedDatum D τ).roots ≤ L := by
  apply iSup_le
  intro O
  obtain ⟨j,rfl⟩ := orb_surjective D O
  obtain ⟨i,w,hw,rfl⟩ := exists_folded_preimage h D j
  obtain ⟨n,hn,rfl⟩ := representative h D τ L hl w hw
  have he := (folded_action D τ).action n (orb D i)
  rw [folded_σ_orb,fixedPerm_apply] at he
  rw [fixedWeyl_apply,← he]
  exact (conjSub_mono n.val (hl i false)).trans (conjSub_eq_self (L.le_normalizer hn)).le

omit hl in
theorem generated : (marked h D τ).Generated := by
  let F := foldedDatum D τ
  let M := marked h D τ
  let R := Subgroup.closure {x : F.roots | ∃ i : M.simple, x ∈ M.X i ∨ x ∈ M.X (M.neg i)}
  change R = ⊤
  apply map_injective F.roots.subtype_injective
  rw [Subgroup.map_top,range_subtype]
  apply le_antisymm (map_subtype_le R)
  apply all_blocks h D τ
  intro i s x hx
  refine ⟨⟨x,F.X_le_roots _ hx⟩,Subgroup.subset_closure ⟨label D i,?_⟩,rfl⟩
  cases s with
  | false => exact Or.inl hx
  | true =>
    right
    change x ∈ (foldedDatum D τ).X ((foldedDatum D τ).neg (orb D i))
    rw [folded_neg_orb]
    exact hx

end Fold

end GI.LogSquared.Exceptional
end

