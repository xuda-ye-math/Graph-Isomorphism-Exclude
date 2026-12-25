module

public import GITheory.FPT.Classification
public import GITheory.FPT.Ledger
public import GITheory.FPT.Outer
public import GIReduce.Abelian.Preliminary.Cover.Lists
public import GITheory.Group.Height.Outer.Order.Classified

@[expose] public section

/-!
# The classified direct preliminary reduction

The branch, list construction, and valid schedule are independent of
the service answers. The invariant bounds pay ordinary and equation
costs separately. Correctness on malformed entry traces is not needed
for these budgets.
-/

namespace GI.Abelian.Preliminary.Cover.Chart

open GI.Service GI.Faithful GI.Height Subgroup

variable {H : Type} {Q I : Type*} [Group H] [Group Q] [DecidableEq H] [DecidableEq I]
    {n : ℕ} (C : Chart H Q I n) (s : C.Lists) (r : Request H) (M : Lifts C.top r.left)

def run : Query (@Stage.Reply H H H) r.Reply :=
  if C.selected then
    script r C.top M C.clip (s.action C) C.residual (s.centers C) C.view C.rows
  else r.conversion

theorem schedule (service : ∀ x : Stage H H H, x.Reply) :
    Stage.Schedule ((C.run s r M).requests service) ∧ (C.run s r M).localCost service = 0 := by
  rw [run]
  split
  · exact Linked.schedule _ _ _ _
  exact ⟨r.conversion_schedule service,rfl⟩

def normalized (full : r.left.map C.top = ⊤) : Query (@Stage.Reply H H H) r.Reply :=
  translate r (C.run s (r.rebase C.top M) (r.rebaseLifts C.top M full)) C.top M

theorem normalized_schedule (full : r.left.map C.top = ⊤)
    (service : ∀ x : Stage H H H, x.Reply) :
    Stage.Schedule ((C.normalized s r M full).requests service) ∧
      (C.normalized s r M full).localCost service = 0 := by
  rw [normalized,translate,Query.requests_bind,Query.requests,List.append_nil,
    Query.localCost_bind,Query.localCost,add_zero]
  exact schedule _ _ _ _ _

variable {G : Type*} [Group G] {K : I → Type} [∀ i, Group (K i)] [∀ i, Finite (K i)]
    {q : H →* G} {π : G →* Q} {e : π.ker ≃* (∀ i, K i)}
    {C s} (h : C.Valid q π e)

include h in
omit [∀ i, Finite (K i)] in
theorem Valid.small (hs : C.selected = false)
    (full : r.left.map C.top = ⊤) (hr : r.Full q) :
    Spec r q ⊥ (C.normalized s r M full) := by
  apply translated _ _ _ _ _ _ π h.top full
  rw [run,ite_eq_right (fun he => Bool.false_ne_true (hs.symm.trans he))]
  exact cheap _ q _ (r.rebase_full q C.top M hr)

variable [Fintype I] (m : Moves π e) (equiv : ∀ i j, Nonempty (K i ≃* K j))
    (hs : s.Correct h) {v : I → ℕ} (p : ∀ i, Admissible (K i) (v i))

include m equiv hs in
theorem Valid.large (selected : C.selected = true)
    {E : ∀ i, Subgroup (K i)} [∀ i, (E i).Normal] (ha : ∀ i, Heavy.Accept (E i))
    (full : r.left.map C.top = ⊤) (hc : Covers π e (r.left.map q))
    (hi : Independent π e (r.right.map q)) :
    Spec r q (product π e (Direct.centers E)) (C.normalized s r M full) := by
  apply translated _ _ _ _ _ _ π h.top full
  rw [run,ite_eq_left selected]
  exact hs.selected_spec h E ha m equiv _ _ (r.rebase_direct C.top M q π h.top full e hc hi)

include h m equiv hs p in
theorem Valid.classified (main : GI.CFSG.Factors) :
    (C.selected = false ∧ Cheap K v ∧
      ∀ (r : Request H) (M : Lifts C.top r.left) (full : r.left.map C.top = ⊤),
        r.Full q → Spec r q ⊥ (C.normalized s r M full)) ∨
    (C.selected = true ∧
      ∃ E : ∀ i, Subgroup (K i), ∃ _ : ∀ i, (E i).Characteristic,
        (∀ i, Heavy.Accept (E i)) ∧ Charges v E ∧
        ∀ (r : Request H) (M : Lifts C.top r.left) (full : r.left.map C.top = ⊤),
          Covers π e (r.left.map q) → Independent π e (r.right.map q) →
          Spec r q (product π e (Direct.centers E)) (C.normalized s r M full)) := by
  rcases direct_charges main.outer_order GI.CFSG.Scale.outer_window p equiv with ⟨none,hc⟩ | ⟨E,hE,ha,hc⟩
  · have he : C.selected = false := by
      rw [← Bool.not_eq_true,h.selected_iff]
      exact not_exists.mpr none
    exact Or.inl ⟨he,hc,fun r M => h.small r M he⟩
  by_cases hn : Nonempty I
  · obtain ⟨i⟩ := hn
    have he := h.selected_iff.mpr ⟨i,E i,inferInstance,ha i⟩
    exact Or.inr ⟨he,E,hE,ha,hc,fun r M => h.large r M m equiv hs he ha⟩
  have : IsEmpty I := not_nonempty_iff.mp hn
  have he : C.selected = false := by
    rw [← Bool.not_eq_true,h.selected_iff]
    exact fun ⟨i,_⟩ => isEmptyElim i
  exact Or.inl ⟨he,by simp [Cheap,total],fun r M => h.small r M he⟩

end GI.Abelian.Preliminary.Cover.Chart
