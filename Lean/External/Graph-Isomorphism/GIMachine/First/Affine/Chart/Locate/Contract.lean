module

public import GIMachine.First.Atom.View
public import GITheory.Table.Fixed.Alternating.Locate

@[expose] public section

/-!
# Interface for listing alternating group candidates

The search may use a natural alternating model in its proof of
correctness. The input words supply only the action degree, generators
and an upper bound for the natural degree.
-/

noncomputable section

namespace GI.RAM.First.Affine.Chart.Locate

open Formula GI.Tables.Fixed.Recognition GI.Tables.Label.Decode

def CandidatesComputer : Prop :=
  ∀ {α : Type} {Γ : Context α} (v : α → Atom.View) (s : ∀ a, List (v a).G)
    (hs : ∀ a, listGroup (s a) = ⊤) (d : α → ℕ)
    (hm : ∀ a, Model (v a).G (d a)),
    Num Γ (fun a => (v a).n) → Image.PermList Γ (fun a => (s a).map (v a).act) →
    Num Γ d → Image.PermList Γ (fun a =>
      (candidates (v a).D (s a) (hs a) (d a) (hm a)).data.map (v a).act)

variable {G : Type} [Group G] {d : ℕ}

abbrev Natural (G : Type) [Group G] (d : ℕ) : Prop :=
  ∃ w, 9 ≤ w ∧ w ≤ d ∧ Nonempty (G ≃* Alt w)

theorem model (h : Natural G d) : Model G d := by
  obtain ⟨w,hw,hd,he⟩ := h
  exact ⟨Fin w,inferInstance,inferInstance,by rw [Fintype.card_fin]; omega,
    by rw [Fintype.card_fin]; exact hd,he⟩

end GI.RAM.First.Affine.Chart.Locate
