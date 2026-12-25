module

public import GIReduce.Bound.Ordinary.TopPrincipal.Selection.Action.Normalized
public import GIReduce.Bound.Ordinary.TopPrincipal.ChiefSection.Descent
public import GITheory.Group.Abelian.PrimitiveOrder

@[expose] public section

/-! # The scalar kernel of a projective normalizer on a matrix basis -/

noncomputable section
namespace GIE.Positions

open GI GI.FiniteAlgebra GI.Vector.Coordinates Module
variable {K G T V : Type} [Field K] [Group G] [Group T] [AddCommGroup V] [Module K V]

variable (τ : ProjectiveRight K T V) (σ : ProjectiveRight K G V)
    (α : G →* MulAut T)
    (full : Submodule.span K (Set.range fun t => (τ.act t).toLinearMap) = ⊤)
    (norm : ∀ g t, ∃ c : Kˣ, (σ.act g).conj (τ.act t).toLinearMap =
      (c : K) • (τ.act (α g⁻¹ t)).toLinearMap)

abbrev inside := σ.conjugation.left.comp α.ker.subtype

include norm in
theorem character [Nontrivial V] (L : (inside σ α).range) :
    ∃ χ : T →* K, ∀ t, L.val (τ.act t).toLinearMap = χ t • (τ.act t).toLinearMap := by
  obtain ⟨_,g,rfl⟩ := L
  have h (t : T) : ∃ c : Kˣ, (σ.act g.val⁻¹).conj (τ.act t).toLinearMap =
      (c : K) • (τ.act t).toLinearMap := by
    simpa only [inv_inv,MonoidHom.mem_ker.mp g.property,MulAut.one_apply] using norm g.val⁻¹ t
  choose c hc using h
  let L := σ.act g.val⁻¹
  have hu (a : T) (x : V) : L (τ.act a x) = (c a : K) • τ.act a (L x) := by
    have hh := LinearMap.congr_fun (hc a) (σ.act g.val⁻¹ x)
    rw [LinearEquiv.conj_apply_apply,LinearEquiv.symm_apply_apply] at hh
    exact hh
  let χ : T →* Kˣ := MonoidHom.mk' c (Normalized.discrepancy_mul τ L c hu)
  exact ⟨(Units.coeHom K).comp χ,hc⟩

include full norm in
theorem character_count [Nontrivial V] [Finite T] :
    Nat.card (inside σ α).range ≤ Nat.card T := by
  choose χ h using character τ σ α norm
  have inj : Function.Injective χ := by
    intro x y e
    apply Subtype.ext
    apply LinearEquiv.toLinearMap_injective
    apply LinearMap.ext_on_range full
    intro i
    exact (h x i).trans ((congrArg (fun f : T →* K => f i • (τ.act i).toLinearMap) e).trans
      (h y i).symm)
  let _ := Fintype.ofFinite T
  have := ((linearIndependent_monoidHom T K).comp χ inj).finite
  let _ := Fintype.ofFinite (inside σ α).range
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]
  simpa only [finrank_pi] using
    ((linearIndependent_monoidHom T K).comp χ inj).fintype_card_le_finrank

include full norm in
theorem stationary [Nontrivial V] [Finite T] :
    ∃ H : Subgroup G, H.index ≤ Nat.card T ^ (Nat.log 2 (Nat.card T)+1) ∧
      ∀ g ∈ H, ∃ c : Kˣ, ∀ v, σ.act g v = (c : K) • v := by
  refine ⟨(inside σ α).ker.map α.ker.subtype,?_,?_⟩
  · rw [Subgroup.index_map_subtype,Subgroup.index_ker,Subgroup.index_ker,pow_succ']
    exact Nat.mul_le_mul (character_count τ σ α full norm)
      (α.range.card_le_card_group.trans (automorphism_count T))
  · rintro _ ⟨g,hg,rfl⟩
    exact (ChiefSection.in_kernel_iff σ g.val).mp hg

end GIE.Positions
