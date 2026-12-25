module

public import GITheory.LogSquared.Exceptional.Valency
public import GITheory.Group.Geck.Types

@[expose] public section

/-!
# Four-node bounds for each valency in the exceptional diagrams
-/

noncomputable section
namespace GI.LogSquared.Exceptional
open Subgroup GI.Geck.Bruhat GI.Height.OuterBudget.Opposite

open GI.Geck RootPairing
variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N]
    {P : RootPairing ι ℤ M N} {b : P.Base}

def ThinBase (b : P.Base) : Prop :=
  ∀ i : b.support, Nat.card {j : b.support //
    Nat.card {k // Neighbour j k} = Nat.card {k // Neighbour i k}} ≤ 4

def Good {r : ℕ} (A : Matrix (Fin r) (Fin r) ℤ) : Prop :=
  ∀ i, (Finset.univ.filter (fun j => Geck.degree A j = Geck.degree A i)).card ≤ 4

theorem good_of_cartan {r : ℕ} {A : Matrix (Fin r) (Fin r) ℤ}
    (h : HasCartan b A) (hg : Good A) : ThinBase b := by
  obtain ⟨s,hs⟩ := h
  have hd (i : Fin r) : Nat.card {j // Neighbour (s i) j} = Geck.degree A i := by
    have he (j : Fin r) : j ≠ i ∧ A i j ≠ 0 ↔ Neighbour (s i) (s j) := by
      unfold Neighbour
      rw [hs]
      exact and_congr (not_congr s.injective.eq_iff).symm Iff.rfl
    rw [← Nat.card_congr (s.subtypeEquiv he),Nat.card_eq_fintype_card,Fintype.card_subtype]
    rfl
  intro i
  obtain ⟨i,rfl⟩ := s.surjective i
  have he (j : Fin r) : Geck.degree A j = Geck.degree A i ↔
      Nat.card {k // Neighbour (s j) k} = Nat.card {k // Neighbour (s i) k} := by rw [hd,hd]
  rw [← Nat.card_congr (s.subtypeEquiv he),Nat.card_eq_fintype_card,Fintype.card_subtype]
  exact hg i

set_option maxHeartbeats 800000 in
theorem thin_split (h : SplitType b) : ThinBase b := by
  rcases h with h|h|h|h|h <;> exact good_of_cartan h (by unfold Good; decide +kernel)

theorem thin_twisted {e : ℕ} (h : TwistedType b e) : ThinBase b := by
  rcases h with ⟨h,_⟩|⟨h,_⟩ <;> exact good_of_cartan h (by unfold Good; decide +kernel)

end GI.LogSquared.Exceptional
end

