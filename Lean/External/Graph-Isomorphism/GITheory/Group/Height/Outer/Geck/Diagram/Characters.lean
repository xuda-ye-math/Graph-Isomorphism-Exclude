module

public import GITheory.Group.Height.Outer.Geck.Diagram.Weights.Roots
public import GITheory.Group.Height.Outer.Geck.Diagram.Separation.Datum
public import GITheory.Group.Height.Outer.Geck.Diagram.Separation.Transport

@[expose] public section

/-!
# The fixed torus on the orbit fields

One representative character per orbit detects a fixed diagonal,
because the other characters are its successive field images.
A field of fixed scalars with at least nine elements also provides
all the witnesses required for separation of two distinct orbits.
-/

noncomputable section
namespace GI.Geck.Bruhat

open RootPairing
open scoped Classical

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N]
    {P : RootPairing ι ℤ M N} {b : P.Base}
    {K : Type*} [Field K]
    [Fintype ι] [P.IsReduced] [Finite K] {e : ℕ}
    (ht : TwistedType b e) (D : Diagram b) (τ : RingAut K)

theorem folded_faithful (c : Coloring b) (d : fixedH D τ)
    (hd : ∀ O, (foldedWeights ht D τ c).χ O d = 1) : d = 1 := by
  have hc (O : Orb D) : (rootCharacter b K O.rep ⟨d.val,d.property.1⟩).val = 1 := by
    rw [← foldedWeights_character ht D τ c,hd]
    rfl
  have he : (⟨d.val,d.property.1⟩ : diagonal b K) = 1 := by
    apply rootCharacter_injective c
    intro i
    rw [map_one]
    apply Units.ext
    let O := orb D i
    have hi : i ∈ orbit D O.rep := by rw [O.orbit_rep]; exact mem_orbit D i
    obtain ⟨n,hn⟩ := (mem_orbit_iff D O.rep i).mp hi
    rw [← hn,fixed_character_pow D τ d,hc,map_one,Units.val_one]
  exact Subtype.ext (congrArg (fun a : diagonal b K => a.val) he)

variable {k : Type*} [Field k] [Finite k] (δ : k →+* K) (hδ : ∀ x, τ (δ x) = δ x)

include hδ

omit [Finite K] in
theorem fixed_order (hq : 8 < Nat.card k) :
    ∃ u : Kˣ, τ u.val = u.val ∧ 7 < orderOf u := by
  obtain ⟨u,hu⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := kˣ)
  refine ⟨Units.map δ.toMonoidHom u,hδ u.val,?_⟩
  have hi : Function.Injective (Units.map δ.toMonoidHom) := by
    intro x y he
    exact Units.ext (δ.injective (congrArg Units.val he))
  rw [orderOf_injective _ hi,hu,Nat.card_units]
  omega

omit [Finite k] in
theorem folded_field_card (O : Orb D) : Nat.card k ≤ Nat.card (blockField ht D τ O) := by
  let f : k → blockField ht D τ O := fun x => ⟨δ x,blockField_mem ht D τ O (hδ x)⟩
  exact Nat.card_le_card_of_injective f fun _ _ he => δ.injective (congrArg Subtype.val he)

theorem folded_separated (hq : 8 < Nat.card k) (c : Coloring b) :
    (foldedDatum D τ).Separation (foldedWeights ht D τ c) := by
  obtain ⟨t,ht',ho⟩ := fixed_order τ δ hδ hq
  refine fold_separated ht D (B := foldedDatum D τ) (L := blockField ht D τ)
    (foldedWeights ht D τ c) t ho (fun _ => Iff.rfl) (fun i => ?_)
  obtain ⟨d,hd,hχ⟩ := fold_transfer ht D τ c t ht' i
  refine ⟨d,hd,fun O => ?_⟩
  exact (foldedWeights_character ht D τ c O d).trans ((congrArg Units.val (hχ O.rep)).trans
    (Units.val_zpow_eq_zpow_val t _))

end GI.Geck.Bruhat
end
