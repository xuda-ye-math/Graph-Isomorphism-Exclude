module

public import GITheory.Group.Height.Outer.Geck.Weyl.FixedGroup
public import GITheory.Group.Height.Outer.Geck.Weyl.TwistGroup
public import GITheory.Group.Height.Outer.Geck.Diagram.Unique.Cell

@[expose] public section

/-!
# Fixed factors of a normalized split cell

The twist preserves the condition that the left factor becomes
negative under inverse conjugation by the monomial factor. Uniqueness
of the normalized expression gives the fixed point condition on each
factor separately.
-/

noncomputable section
namespace GI.Geck.Bruhat

open RootPairing
open scoped Classical

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N] {P : RootPairing ι ℤ M N}
  [Fintype ι] [P.IsReduced] {b : P.Base} {K : Type*} [Field K] {j : ι}

variable [Finite K] (D : Diagram b) (τ : RingAut K)

theorem twist_upper {g : group b K} (hg : g.val ∈ (splitDatum b K).U) :
    (D.twist τ g).val ∈ (splitDatum b K).U :=
  (twist_U D τ).le ⟨g,hg,rfl⟩

theorem twist_lower {g : group b K} (hg : g.val ∈ (splitDatum b K).opposite) :
    (D.twist τ g).val ∈ (splitDatum b K).opposite :=
  (twist_opposite D τ).le ⟨g,hg,rfl⟩

theorem fixed_factors {u v : Rep b K} (hu : u ∈ (splitDatum b K).U)
    (hv : v ∈ (splitDatum b K).U) (n : monomial b K)
    (hn : n.val⁻¹ * u * n.val ∈ (splitDatum b K).opposite)
    (hg : u * n.val * v ∈ fixedGroup D τ) :
    u ∈ fixedGroup D τ ∧ n.val ∈ fixedGroup D τ ∧ v ∈ fixedGroup D τ := by
  have hle := (splitDatum b K).U_le _ (split_X_le b K)
  let x : group b K := ⟨u,hle hu⟩
  let y : group b K := ⟨v,hle hv⟩
  let m : group b K := ⟨n.val,monomial_le b K n.property⟩
  have he := (fixedGroup_val D τ (x*m*y)).mp hg
  rw [map_mul,map_mul] at he
  have ht := twist_lower D τ (g := m⁻¹ * x * m) hn
  rw [map_mul,map_mul,map_inv] at ht
  obtain ⟨hx,hm,hy⟩ := cell_unique hu hv (twist_upper D τ (g := x) hu)
    (twist_upper D τ (g := y) hv) n (twistMonomial D τ n) hn ht
    (congrArg Subtype.val he.symm)
  exact ⟨(fixedGroup_val D τ x).mpr (Subtype.ext hx.symm),
    (fixedGroup_val D τ m).mpr (Subtype.ext (congrArg (fun z : monomial b K => z.val) hm.symm)),
    (fixedGroup_val D τ y).mpr (Subtype.ext hy.symm)⟩

end GI.Geck.Bruhat
end
