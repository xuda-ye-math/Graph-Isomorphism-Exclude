module

public import GITheory.Group.Height.Outer.Geck.Diagram.Unique.Cell
public import GITheory.Group.Height.Outer.Geck.Diagram.Unique.Partition
public import GITheory.Group.Height.Outer.Geck.Collect.Parabolic

@[expose] public section

/-!
# Refinement of split Bruhat cells by a partition of the positive roots

Partition the left positive factor according to the signs after inverse
Weyl transport. The part staying positive can be moved to the right.
The remaining part is exactly of the form required for uniqueness.
-/

namespace GI.Geck.Bruhat

open RootPairing

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N]
    {P : RootPairing ι ℤ M N} {b : P.Base} [Fintype ι] [P.IsReduced]
    {K : Type*} [Field K]

theorem transport_positive_part {S : ι → Prop} {A : Subgroup (Rep b K)}
    (n : monomial b K)
    (hr : ∀ i, b.IsPos i → S i →
      (splitDatum b K).X ((splitDatum b K).σ n⁻¹ i) ≤ A)
    {x : Rep b K} (hx : x ∈ ⨆ i, ⨆ _ : b.IsPos i ∧ S i, (frame b K i).root) :
    n.val⁻¹ * x * n.val ∈ A := by
  have hle : conjSub n.val⁻¹
      (⨆ i, ⨆ _ : b.IsPos i ∧ S i, (frame b K i).root) ≤ A := by
    simp only [conjSub_iSup]
    refine iSup_le fun i => iSup_le fun hi => ?_
    change conjSub (n⁻¹).val ((splitDatum b K).X i) ≤ A
    exact ((split_action b K).action n⁻¹ i).le.trans (hr i hi.1 hi.2)
  have he := hle (conjSub_mem n.val⁻¹ hx)
  rwa [inv_inv] at he

theorem cell_exists (hp : PositivePartition b K) (g : Rep b K) (hg : g ∈ group b K) :
    ∃ u ∈ (splitDatum b K).U, ∃ n : monomial b K, ∃ v ∈ (splitDatum b K).U,
      g = u * n.val * v ∧ n.val⁻¹ * u * n.val ∈ (splitDatum b K).opposite := by
  obtain ⟨u,hu,a,ha,v,hv,he⟩ := split_cells b K (split_support b K) g hg
  let D := splitDatum b K
  let n : monomial b K := ⟨a,ha⟩
  let S : ι → Prop := fun i => ¬ D.pos (D.σ n⁻¹ i)
  obtain ⟨x,hx,y,hy,hu'⟩ := hp S u hu
  have hx' : x ∈ D.U := by
    have hle : (⨆ i, ⨆ _ : b.IsPos i ∧ S i, (frame b K i).root) ≤ D.U :=
      iSup_le fun i => iSup_le fun hi => root_upper hi.1
    exact hle hx
  have hnx : n.val⁻¹ * x * n.val ∈ D.opposite :=
    transport_positive_part (S := S) n (fun _ _ h => D.X_le_opposite h) hx
  have hny : n.val⁻¹ * y * n.val ∈ D.U :=
    transport_positive_part (S := fun i => ¬ S i) n
      (fun _ _ h => D.X_le_U (not_not.mp h)) hy
  refine ⟨x,hx',n,_,D.U.mul_mem hny hv,?_,hnx⟩
  rw [he,hu']
  change x * y * a * v = x * a * (a⁻¹ * y * a * v)
  simp only [mul_assoc,mul_inv_cancel_left]

end GI.Geck.Bruhat
