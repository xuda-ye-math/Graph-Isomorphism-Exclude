module

public import GITheory.Vector.Homogeneous.Quartic.Residual.Rank
public import GITheory.Vector.Homogeneous.Quartic.Residual.Transport
public import GITheory.Vector.Homogeneous.Quartic.Residual.Join

@[expose] public section

/-!
# Simple coordinate count for a residual central quotient

Choose one perfect lift per simple coordinate. Their join is normal
in the ambient group. Faithfulness on each nonzero invariant subspace
of this join makes all the lifts active on a single simple constituent.
Its dimension is therefore at least two to the number of coordinates.
-/

namespace GI.Quartic

open GI.RadicalFree GI.Linear Subgroup

variable {G : Type} [Group G] [Finite G] (K : Subgroup G) (C : Subgroup K)
    [(C.map K.subtype).Normal] {Q : Type} [Group Q] (p : C →* Q)
    (ho : Function.Surjective p) (hz : p.ker ≤ center C) (hr : RadicalFree Q)
    [Fintype (minima Q)] (P : ∀ M : minima Q, Power M)
    {F U : Type} [Field F] [AddCommGroup U] [Module F U] [Finite U]
    (σ : K →* (U ≃ₗ[F] U))
    (hsub : ∀ D : Subgroup K, (D.map K.subtype).Normal →
      ∀ W : Submodule F U, W ≠ ⊥ → (∀ g ∈ D, ∀ x ∈ W, σ g x ∈ W) →
        ∀ g ∈ D, (∀ x ∈ W, σ g x = x) → g = 1)
    (hf : Function.Injective σ)

include ho hz hr hsub hf

theorem residual_rank (hn : Nonempty (Index P)) :
    2^Nat.card (Index P) ≤ Module.finrank F U := by
  classical
  let D := fun i => Classical.choice (exists_lift p ho (component P i) (component_injective P i))
  let L := fun i => (D i).L
  let f := Residual.family K C σ L
  have hnt : ∀ i, Nontrivial (L i) := fun i => (D i).onto.nontrivial
  have ha : Family.Active Finset.univ f := Residual.active K C σ L hf
  obtain ⟨i⟩ := hn
  have : Nontrivial U := ha.nontrivial (Finset.mem_univ i)
  have hc : Family.Commuting Finset.univ f := by
    intro a _ b _ hne x y
    have hle := (D a).commute (D b) hz (components_commute P a b hne)
    have he := mem_centralizer_iff.mp (hle x.property) y.val y.property
    have he' := congrArg (σ.comp C.subtype) he.symm
    rw [map_mul,map_mul] at he'
    exact DFunLike.congr_fun he'
  have ht : Family.Invariant Finset.univ f ⊤ := fun _ _ _ _ _ => Submodule.mem_top
  obtain ⟨W,hw,_,hb,hs⟩ := Family.constituent ht top_ne_bot
  have : Nontrivial W := Submodule.nontrivial_iff_ne_bot.mpr hb
  have hnormal := Residual.normal K C _ (Residual.stable p ho hz hr P D)
  have hfix := hsub _ hnormal W hb (Residual.invariant K C σ L hw)
  have ha' := Residual.restrict_active K C σ L hw hfix
  have hh := hs.rank_floor ha' (hw.restrict_commuting hc)
  rw [Finset.card_univ,← Nat.card_eq_fintype_card] at hh
  exact hh.trans W.finrank_le

theorem residual_count :
    Nat.card (Index P) ≤ Nat.clog 2 (Module.finrank F U + 1) := by
  rcases isEmpty_or_nonempty (Index P) with h|h
  · rw [Nat.card_eq_fintype_card,Fintype.card_eq_zero_iff.mpr h]
    exact Nat.zero_le _
  exact ((Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mpr
    (Nat.lt_succ_of_le (residual_rank K C p ho hz hr P σ hsub hf h))).le

end GI.Quartic
