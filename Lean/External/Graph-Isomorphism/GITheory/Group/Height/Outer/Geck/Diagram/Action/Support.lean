module

public import GITheory.Group.Height.Outer.Geck.Diagram.Action.Laws
public import GITheory.Group.Height.Outer.Geck.Bruhat.SplitHeight

@[expose] public section

/-!
# Triangular and torus bounds for the folded datum

The diagram action preserves height, so all roots within a given block
have the same sign. The triangular support and order statements for
the split groups therefore pass to the folded subgroups.
-/

noncomputable section
namespace GI.Geck.Bruhat

open RootPairing
open scoped Classical

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N] {P : RootPairing ι ℤ M N}
  [Fintype ι] [P.IsReduced] {b : P.Base} {K : Type*} [Field K] [Finite K]
  (D : Diagram b) (τ : RingAut K)

omit [Finite K] in
theorem orbitBlock_le_U (K : Type*) [Field K] {O : Orb D} (h : b.IsPos O.rep) :
    orbitBlock D K O ≤ (splitDatum b K).U := by
  refine iSup_le fun i => iSup_le fun hi => (splitDatum b K).X_le_U (i := i) ?_
  apply (orb_pos_rep D i).mp
  rwa [(O.eq_iff i).mpr hi]

omit [Finite K] in
theorem orbitBlock_le_opposite (K : Type*) [Field K] {O : Orb D} (h : ¬b.IsPos O.rep) :
    orbitBlock D K O ≤ (splitDatum b K).opposite := by
  refine iSup_le fun i => iSup_le fun hi => (splitDatum b K).X_le_opposite (i := i) ?_
  apply mt (orb_pos_rep D i).mpr
  rwa [(O.eq_iff i).mpr hi]

theorem fixedBlock_le_U {O : Orb D} (h : b.IsPos O.rep) :
    fixedBlock D τ O ≤ (splitDatum b K).U :=
  inf_le_left.trans (orbitBlock_le_U D K h)

theorem fixedBlock_le_opposite {O : Orb D} (h : ¬b.IsPos O.rep) :
    fixedBlock D τ O ≤ (splitDatum b K).opposite :=
  inf_le_left.trans (orbitBlock_le_opposite D K h)

theorem folded_U_le : (foldedDatum D τ).U ≤ (splitDatum b K).U :=
  iSup_le fun O => iSup_le fun h => fixedBlock_le_U D τ (O := O) h

theorem folded_opposite_le : (foldedDatum D τ).opposite ≤ (splitDatum b K).opposite :=
  iSup_le fun O => iSup_le fun h => fixedBlock_le_opposite D τ (O := O) h

theorem folded_U_le_fixed :
    (foldedDatum D τ).U ≤ (splitDatum b K).U ⊓ fixedGroup D τ :=
  le_inf (folded_U_le D τ) ((foldedDatum D τ).U_le _ (fun _ => inf_le_right))

theorem folded_opposite_le_fixed :
    (foldedDatum D τ).opposite ≤ (splitDatum b K).opposite ⊓ fixedGroup D τ :=
  le_inf (folded_opposite_le D τ) ((foldedDatum D τ).opposite_le _ (fun _ => inf_le_right))

theorem folded_disjoint : Disjoint (foldedDatum D τ).opposite (foldedDatum D τ).U :=
  (split_disjoint b K).mono (folded_opposite_le D τ) (folded_U_le D τ)

theorem folded_isPGroup {p : ℕ} [Fact p.Prime] [CharP K p] :
    IsPGroup p (foldedDatum D τ).U :=
  (split_isPGroup b K).of_injective (Subgroup.inclusion (folded_U_le D τ))
    (Subgroup.inclusion_injective _)

theorem folded_H_abelian (s : Coloring b) : IsMulCommutative (foldedDatum D τ).H := by
  apply isMulCommutative_iff.mpr
  intro g h
  have he := isMulCommutative_iff.mp (diagonal_abelian s K) ⟨g.val,g.property.1⟩ ⟨h.val,h.property.1⟩
  exact Subtype.ext (congrArg (fun d : diagonal b K => d.val) he)

theorem folded_H_card_dvd : Nat.card (foldedDatum D τ).H ∣ Nat.card (diagonal b K) :=
  Subgroup.card_dvd_of_le inf_le_left

theorem folded_torus_prime (s : Coloring b) :
    ¬ ringChar K ∣ Nat.card (foldedDatum D τ).H :=
  fun h => split_torus_prime s K (h.trans (folded_H_card_dvd D τ))

end GI.Geck.Bruhat
end
