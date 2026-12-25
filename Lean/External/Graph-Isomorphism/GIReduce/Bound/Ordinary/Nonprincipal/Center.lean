module

public import GITheory.FPT.Classification
public import GIReduce.Abelian.Preliminary.Cover.Normalized

@[expose] public section

/-!
# The center subgroup named by the direct preliminary computation

The subgroup used for the final equation is determined by the
computed lists before any service replies. The product formula
identifies it for every accepted family. If no row is selected
the subgroup is trivial and the query uses only conversion.
-/

namespace GI.Abelian.Preliminary.Cover.Chart

open GI.Service GI.Faithful GI.Height Subgroup

variable {H : Type} {Q I : Type*} [Group H] [Group Q] [DecidableEq H] [DecidableEq I]
    {n : ℕ} {C : Chart H Q I n} {G : Type*} [Group G]
    {K : I → Type} [∀ i, Group (K i)] [∀ i, Finite (K i)] [Fintype I]
    {q : H →* G} {π : G →* Q} {e : π.ker ≃* (∀ i, K i)}
    (h : C.Valid q π e) (m : Moves π e) (equiv : ∀ i j, Nonempty (K i ≃* K j))

def denotedCenter (C : Chart H Q I n) (q : H →* G) : Subgroup G :=
  if C.selected then (listGroup (C.computed.centers C)).map q else ⊥

include h in
theorem Valid.center_eq (hs : C.selected = true) {E : ∀ i, Subgroup (K i)}
    [∀ i, (E i).Normal] (ha : ∀ i, Heavy.Accept (E i)) :
    C.denotedCenter q = product π e (Direct.centers E) := by
  rw [denotedCenter,ite_eq_left hs,h.computed_correct.centers_eq h E ha,
    map_comap_eq_self_of_surjective h.onto]

include h m equiv

theorem Valid.center_structure :
    (C.denotedCenter q).Normal ∧ IsMulCommutative (C.denotedCenter q) ∧
      C.denotedCenter q ≤ π.ker := by
  cases hs : C.selected with
  | false =>
    rw [denotedCenter,ite_eq_right (fun he => Bool.false_ne_true (hs.symm.trans he))]
    exact ⟨inferInstance,inferInstance,bot_le⟩
  | true =>
    obtain ⟨E,_,ha⟩ := h.accepted hs equiv
    rw [h.center_eq hs ha]
    refine ⟨m.centers ha,?_,product_le _ _ _⟩
    rw [← center_product]
    exact le_centralizer_iff_isMulCommutative.mp (le_trans inf_le_right
      (centralizer_le (show (product π e E ⊓ centralizer (product π e E : Set G) :
        Subgroup G) ≤ product π e E from inf_le_left)))

theorem Valid.run_spec (r : Request H) (M : Lifts C.top r.left)
    (hr : r.Full q) (hn : r.Normalized q π e) :
    Spec r q (C.denotedCenter q) (C.run C.computed r M) := by
  cases hs : C.selected with
  | false =>
    rw [run,ite_eq_right (fun he => Bool.false_ne_true (hs.symm.trans he))]
    exact cheap _ _ _ hr
  | true =>
    obtain ⟨E,_,ha⟩ := h.accepted hs equiv
    rw [run,ite_eq_left hs,h.center_eq hs ha]
    exact h.computed_correct.selected_spec h E ha m equiv r M hn

theorem Valid.center_bound (main : GI.CFSG.Factors) {v : I → ℕ}
    (p : ∀ i, Admissible (K i) (v i)) :
    Nat.clog 2 (Nat.card (C.denotedCenter q)) ≤ total v := by
  rcases h.run_charged m equiv main p with ⟨hs,_⟩ | ⟨hs,E,_,ha,hc,_⟩
  · rw [denotedCenter,ite_eq_right (fun he => Bool.false_ne_true (hs.symm.trans he))]
    simp
  rw [h.center_eq hs ha]
  apply le_trans _ hc.center
  apply Nat.clog_le_of_le_pow
  let f := packed π e (Direct.centers E)
  apply (Nat.card_le_card_of_surjective f.rangeRestrict f.rangeRestrict_surjective).trans
  rw [Nat.card_pi,total,← Finset.prod_pow_eq_pow_sum]
  apply Finset.prod_le_prod
  intro i _
  rw [Direct.centers,card_map_of_injective (E i).subtype_injective]
  exact Nat.le_pow_clog (by decide) _

end GI.Abelian.Preliminary.Cover.Chart
