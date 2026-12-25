module

public import GITheory.FPT.Classification
public import GIReduce.Abelian.Preliminary.Cover.Run
public import GIReduce.Abelian.Heavy.Central.Lists

@[expose] public section

/-!
# The computed direct reduction

The only external queries are the matching, ordinary, and abelian
stages themselves. Local testing and all denominator lists use the
given permutation chart. The classification hypothesis is needed for
the numerical prices, independently of the exactness of the reduction.
-/

namespace GI.Abelian.Preliminary.Cover.Chart

open GI.Service GI.Faithful GI.Height Subgroup

variable {H : Type} {Q I : Type*} [Group H] [Group Q] [DecidableEq H] [DecidableEq I]
    {n : ℕ} (C : Chart H Q I n)

def computed : C.Lists where
  center i := Heavy.Compute.centerList (C.view.restrict C.top.ker) C.kernel
    C.kernel_generated (C.denominator i)
  centralizer i := Heavy.Compute.centralizerList (C.view.restrict C.top.ker) C.kernel
    C.kernel_generated (C.denominator i)

def solve (r : Request H) (M : Lifts C.top r.left) (full : r.left.map C.top = ⊤) :=
  C.normalized C.computed r M full

theorem solve_schedule (r : Request H) (M : Lifts C.top r.left) (full : r.left.map C.top = ⊤)
    (f : ∀ x : Stage H H H, x.Reply) :
    Stage.Schedule ((C.solve r M full).requests f) ∧ (C.solve r M full).localCost f = 0 :=
  C.normalized_schedule _ _ _ _ _

variable {G : Type*} [Group G] {K : I → Type} [∀ i, Group (K i)] [∀ i, Finite (K i)]
    {q : H →* G} {π : G →* Q} {e : π.ker ≃* (∀ i, K i)}
    {C} (h : C.Valid q π e)

theorem Valid.computed_correct : C.computed.Correct h := by
  constructor
  · intro i E _ ha
    exact Heavy.Compute.centerList_correct _ _ _ _ (h.entry_onto i) (h.denominator_eq i) ha
  intro i E _ ha
  exact Heavy.Compute.centralizerList_correct _ _ _ _ (h.entry_onto i) (h.denominator_eq i) ha

variable [Fintype I] (m : Moves π e) (equiv : ∀ i j, Nonempty (K i ≃* K j))
    (r : Request H) (M : Lifts C.top r.left) (full : r.left.map C.top = ⊤)

include h m equiv in
theorem Valid.exact (hr : r.Full q) (hc : Covers π e (r.left.map q))
    (hi : Independent π e (r.right.map q)) :
    ∃ Z : Subgroup G, IsMulCommutative Z ∧ Spec r q Z (C.solve r M full) := by
  cases hs : C.selected with
  | false => exact ⟨⊥,inferInstance,h.small r M hs full hr⟩
  | true =>
    obtain ⟨E,_,ha⟩ := h.accepted hs equiv
    have := m.accepted ha
    have comm : IsMulCommutative (product π e (Direct.centers E)) := by
      rw [← center_product]
      exact le_centralizer_iff_isMulCommutative.mp (le_trans inf_le_right
        (centralizer_le (show (product π e E ⊓ centralizer (product π e E : Set G) :
          Subgroup G) ≤ product π e E from inf_le_left)))
    exact ⟨_,comm,h.large r M m equiv h.computed_correct hs ha full hc hi⟩

include h m equiv in
theorem Valid.charged (main : GI.CFSG.Factors) {v : I → ℕ}
    (p : ∀ i, Admissible (K i) (v i)) :
    (C.selected = false ∧ Cheap K v ∧
      ∀ (r : Request H) (M : Lifts C.top r.left) (full : r.left.map C.top = ⊤),
        r.Full q → Spec r q ⊥ (C.solve r M full)) ∨
    (C.selected = true ∧
      ∃ E : ∀ i, Subgroup (K i), ∃ _ : ∀ i, (E i).Characteristic,
        (∀ i, Heavy.Accept (E i)) ∧ Charges v E ∧
        ∀ (r : Request H) (M : Lifts C.top r.left) (full : r.left.map C.top = ⊤),
          Covers π e (r.left.map q) → Independent π e (r.right.map q) →
          Spec r q (product π e (Direct.centers E)) (C.solve r M full)) :=
  h.classified m equiv h.computed_correct p main

end GI.Abelian.Preliminary.Cover.Chart
