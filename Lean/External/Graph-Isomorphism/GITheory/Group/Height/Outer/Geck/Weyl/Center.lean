module

public import GITheory.Group.Height.Outer.Geck.Weyl.Split
public import GITheory.Group.Height.Outer.Geck.Bruhat.Split

@[expose] public section

/-!
# The center of the split Geck group

The Bruhat decomposition places central elements in the positive
group times the diagonal. If the positive group has no nonidentity
diagonal fixed points, each such element is diagonal. The full set
of root characters then detects it.
-/

namespace GI.Geck.Bruhat

open RootPairing

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N] {P : RootPairing ι ℤ M N}
  [Fintype ι] [P.IsReduced] {b : P.Base} {K : Type*} [Field K]

theorem split_normalizer_product (s : Coloring b) (h : (splitDatum b K).Laws)
    (hd : Disjoint (splitDatum b K).opposite (splitDatum b K).U)
    {g : Rep b K} (hg : g ∈ group b K)
    (hn : g ∈ Subgroup.normalizer ((splitDatum b K).U : Set (Rep b K))) :
    ∃ u ∈ (splitDatum b K).U, ∃ d ∈ diagonal b K, g = u*d := by
  let D := splitDatum b K
  have hs := D.separated_of_weights (splitWeights s K) hd
  apply (D.mem_B h).mp
  obtain ⟨u,hu,m,hm,v,hv,rfl⟩ := split_cells b K h.support g hg
  have h₁ := mul_mem hn (inv_mem (D.U.le_normalizer hv))
  rw [mul_inv_cancel_right] at h₁
  have h₂ := mul_mem (inv_mem (D.U.le_normalizer hu)) h₁
  rw [inv_mul_cancel_left] at h₂
  have ht := (D.representative_normalizes h hs ⟨m,hm⟩).mp h₂
  exact D.B.mul_mem (D.B.mul_mem (Subgroup.mem_sup_left hu) (Subgroup.mem_sup_right ht))
    (Subgroup.mem_sup_left hv)

theorem diagonal_eq_one_of_central (s : Coloring b) {d : diagonal b K}
    (h : ∀ x ∈ group b K, x * d.val = d.val * x) : d = 1 := by
  apply rootCharacter_injective s
  intro i
  rw [map_one]
  apply ((splitWeights s K).fixes_one_iff i d).mp
  change d.val * (frame b K i).element 1 * d.val⁻¹ = (frame b K i).element 1
  rw [← h _ ((frame b K i).element_mem 1),mul_inv_cancel_right]

theorem split_center (s : Coloring b) (h : (splitDatum b K).Laws)
    (hd : Disjoint (splitDatum b K).opposite (splitDatum b K).U)
    (hu : ∀ x ∈ (splitDatum b K).U, (∀ d ∈ diagonal b K, d*x = x*d) → x = 1) :
    Subgroup.center (group b K) = ⊥ := by
  let _ := diagonal_abelian s K
  apply bot_unique
  intro z hz
  have hc (x : Rep b K) (hx : x ∈ group b K) : x*z.val = z.val*x :=
    congrArg Subtype.val (Subgroup.mem_center_iff.mp hz ⟨x,hx⟩)
  have hn : z.val ∈ Subgroup.normalizer ((splitDatum b K).U : Set (Rep b K)) :=
    Subgroup.centralizer_le_normalizer _ (Subgroup.mem_centralizer_iff.mpr
      (fun x hx => hc x ((splitDatum b K).U_le _ (split_X_le b K) hx)))
  obtain ⟨u,hU,d,hD,he⟩ := split_normalizer_product s h hd z.property hn
  have he' : u = 1 := by
    apply hu u hU
    intro t ht
    have h₁ := hc t (monomial_le b K (diagonal_le_monomial b K ht))
    rw [he,← mul_assoc,mul_assoc u d t,setLike_mul_comm hD ht,← mul_assoc] at h₁
    exact mul_right_cancel h₁
  rw [he',one_mul] at he
  have hz' : z.val ∈ diagonal b K := he.symm ▸ hD
  have ho := diagonal_eq_one_of_central s (d := ⟨z.val,hz'⟩) hc
  exact Subgroup.mem_bot.mpr (Subtype.ext (congrArg (fun a : diagonal b K => a.val) ho))

end GI.Geck.Bruhat
