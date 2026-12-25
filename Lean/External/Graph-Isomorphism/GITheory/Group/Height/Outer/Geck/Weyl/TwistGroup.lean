module

public import GITheory.Group.Height.Outer.Geck.Weyl.Twist
public import GITheory.Group.Height.Outer.Geck.Bruhat.Restrict
public import GITheory.Group.Height.Outer.Geck.Bruhat.SplitData
public import GITheory.Group.Height.Outer.Geck.Positive.Pairing

@[expose] public section

/-!
# Stability of the split subgroups under diagram twists

Work inside the generated group. The root action preserves the
positive and negative halves, and the monomial and diagonal subgroups
are stable under the same automorphism.
-/

noncomputable section
namespace GI.Geck.Bruhat

open RootPairing
open scoped Classical

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N] {P : RootPairing ι ℤ M N}
  [Fintype ι] [P.IsReduced] {b : P.Base} {K : Type*} [Field K] {j : ι}

variable [Finite K] (D : Diagram b) (τ : K ≃+* K)

private theorem twist_map_eq (A : Subgroup (group b K))
    (h : A.map (D.twist τ).toMonoidHom ≤ A) : A.map (D.twist τ).toMonoidHom = A := by
  let _ : Finite (group b K) := Finite.of_injective (fun g : group b K => g.val.toFun)
    (fun _ _ he => Subtype.ext (LinearEquiv.ext (congrFun he)))
  let f : A → A := fun g => ⟨D.twist τ g.val,h ⟨g.val,g.property,rfl⟩⟩
  have hi : Function.Injective f := fun _ _ he =>
    Subtype.ext ((D.twist τ).injective (congrArg Subtype.val he))
  refine le_antisymm h (fun g hg => ?_)
  obtain ⟨u,hu⟩ := Finite.surjective_of_injective hi ⟨g,hg⟩
  exact ⟨u.val,u.property,congrArg Subtype.val hu⟩

theorem twist_map_monomial :
    ((monomial b K).subgroupOf (group b K)).map (D.twist τ).toMonoidHom =
      (monomial b K).subgroupOf (group b K) := by
  apply twist_map_eq
  rintro _ ⟨g,hg,rfl⟩
  exact twist_monomial D τ (g := g) hg

theorem twist_map_diagonal :
    ((diagonal b K).subgroupOf (group b K)).map (D.twist τ).toMonoidHom =
      (diagonal b K).subgroupOf (group b K) := by
  apply twist_map_eq
  rintro _ ⟨g,hg,rfl⟩
  exact twist_diagonal D τ (g := g) hg

theorem twist_family (R : ι → Prop) (hr : ∀ i, R i → R (D.root i)) :
    (⨆ i, ⨆ _ : R i, (frame b K i).root.subgroupOf (group b K)).map
      (D.twist τ).toMonoidHom =
      ⨆ i, ⨆ _ : R i, (frame b K i).root.subgroupOf (group b K) := by
  apply twist_map_eq
  simp only [Subgroup.map_iSup,twist_root]
  apply iSup_le
  intro i
  apply iSup_le
  intro hi
  exact le_iSup₂ (f := fun i (_ : R i) => (frame b K i).root.subgroupOf (group b K))
    (D.root i) (hr i hi)

omit [Finite K] in
theorem twist_pos (i : ι) : b.IsPos (D.root i) ↔ b.IsPos i := by
  change 0 < b.height (D.root i) ↔ 0 < b.height i
  rw [diagram_height]

theorem twist_U :
    ((splitDatum b K).U.subgroupOf (group b K)).map (D.twist τ).toMonoidHom =
      (splitDatum b K).U.subgroupOf (group b K) := by
  rw [← (splitDatum b K).restrict_U _ (split_N_le b K) (split_X_le b K)]
  exact twist_family D τ b.IsPos fun i => (twist_pos D i).mpr

theorem twist_opposite :
    ((splitDatum b K).opposite.subgroupOf (group b K)).map (D.twist τ).toMonoidHom =
      (splitDatum b K).opposite.subgroupOf (group b K) := by
  rw [← (splitDatum b K).restrict_opposite _ (split_N_le b K) (split_X_le b K)]
  exact twist_family D τ (fun i => ¬b.IsPos i) fun i => mt (twist_pos D i).mp

end GI.Geck.Bruhat
end
