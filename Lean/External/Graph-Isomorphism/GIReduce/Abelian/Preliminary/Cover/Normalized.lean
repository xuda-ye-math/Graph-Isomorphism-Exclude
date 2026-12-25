module

public import GITheory.FPT.Classification
public import GIReduce.Abelian.Preliminary.Cover.Solve

@[expose] public section

/-!
# Entry point for an already normalized direct request

An affine transporter may have a proper common top image. Such an
input skips normalization and therefore needs no lift to the original
unrestricted top. All list and schedule bounds remain valid.
-/

namespace GI.Abelian.Preliminary.Cover.Chart

open GI.Service GI.Faithful GI.Height Subgroup

variable {H : Type} {Q I : Type*} [Group H] [Group Q] [DecidableEq H] [DecidableEq I]
    {n : ℕ} {C : Chart H Q I n} {G : Type*} [Group G]
    {K : I → Type} [∀ i, Group (K i)] [∀ i, Finite (K i)] [Fintype I]
    {q : H →* G} {π : G →* Q} {e : π.ker ≃* (∀ i, K i)}
    (h : C.Valid q π e) (m : Moves π e) (equiv : ∀ i j, Nonempty (K i ≃* K j))

include h m equiv

theorem Valid.run_exact (r : Request H) (M : Lifts C.top r.left)
    (hr : r.Full q) (hn : r.Normalized q π e) :
    ∃ Z : Subgroup G, IsMulCommutative Z ∧ Spec r q Z (C.run C.computed r M) := by
  rw [run]
  split
  next selected =>
    obtain ⟨E,_,ha⟩ := h.accepted selected equiv
    refine ⟨_,?_,h.computed_correct.selected_spec h E ha m equiv r M hn⟩
    rw [← center_product]
    exact le_centralizer_iff_isMulCommutative.mp (le_trans inf_le_right
      (centralizer_le (show (product π e E ⊓ centralizer (product π e E : Set G) :
        Subgroup G) ≤ product π e E from inf_le_left)))
  exact ⟨⊥,inferInstance,cheap _ _ _ hr⟩

theorem Valid.run_charged (main : GI.CFSG.Factors) {v : I → ℕ}
    (p : ∀ i, Admissible (K i) (v i)) :
    (C.selected = false ∧ Cheap K v ∧
      ∀ (r : Request H) (M : Lifts C.top r.left),
        r.Full q → Spec r q ⊥ (C.run C.computed r M)) ∨
    (C.selected = true ∧
      ∃ E : ∀ i, Subgroup (K i), ∃ _ : ∀ i, (E i).Characteristic,
        (∀ i, Heavy.Accept (E i)) ∧ Charges v E ∧
        ∀ (r : Request H) (M : Lifts C.top r.left), r.Normalized q π e →
          Spec r q (product π e (Direct.centers E)) (C.run C.computed r M)) := by
  rcases h.charged m equiv main p with ⟨hs,hc,_⟩ | ⟨hs,E,hE,ha,hc,_⟩
  · refine Or.inl ⟨hs,hc,fun r M hr => ?_⟩
    rw [run,ite_eq_right (fun he => Bool.false_ne_true (hs.symm.trans he))]
    exact cheap _ _ _ hr
  refine Or.inr ⟨hs,E,hE,ha,hc,fun r M hn => ?_⟩
  rw [run,ite_eq_left hs]
  exact h.computed_correct.selected_spec h E ha m equiv r M hn

end GI.Abelian.Preliminary.Cover.Chart
