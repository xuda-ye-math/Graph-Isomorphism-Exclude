module

public import GIReduce.Graph.Recovery.Index

@[expose] public section

/-!
# Local degree bounds independent of the number of prescriptions
-/

namespace GI.Recovery.Gadget
open Vertex

variable {n m d : ℕ} {G : SimpleGraph (Fin n)} (f : Fin m ↪ Fin n)

theorem base_degree (h : DegreeBound G d) (x : Fin n) :
    ((graph G f).neighborSet (base x)).ncard ≤ d + 3 := by
  let linked : Set (Vertex n m) := {v | ∃ i, v = path i.succ ∧ x = f i}
  have one : linked.ncard ≤ 1 := by
    apply Set.ncard_le_one_iff_subsingleton.mpr
    rintro _ ⟨i,rfl,hi⟩ _ ⟨j,rfl,hj⟩
    rw [f.injective (hi.symm.trans hj)]
  let old : Set (Vertex n m) := base '' G.neighborSet x
  have old_le : old.ncard ≤ d := (Set.ncard_image_le (f := base) (Set.toFinite _)).trans (h x)
  have sub : (graph G f).neighborSet (base x) ⊆
      insert (pin x true) (insert (pin x false) (old ∪ linked)) := by
    rintro (y | ⟨y,b⟩ | j) hxy
    · exact Or.inr (Or.inr (Or.inl ⟨y,hxy,rfl⟩))
    · change x = y at hxy
      subst y
      cases b <;> simp
    · obtain ⟨i,hi,hx⟩ := (show ∃ i, j = i.succ ∧ x = f i from hxy)
      exact Or.inr (Or.inr (Or.inr ⟨i,congrArg path hi,hx⟩))
  refine (Set.ncard_le_ncard sub).trans ((Set.ncard_insert_le _ _).trans ?_)
  have h₁ := Set.ncard_insert_le (pin x false) (old ∪ linked)
  have h₂ := Set.ncard_union_le old linked
  omega

/-- The three possible neighbors lie on the left, on the right, or in the base. -/
theorem path_degree (G : SimpleGraph (Fin n)) (j : Fin (m+1)) :
    ((graph G f).neighborSet (path j)).ncard ≤ 3 := by
  let left : Set (Vertex n m) := {v | ∃ k, v = path k ∧ k.val + 1 = j.val}
  let right : Set (Vertex n m) := {v | ∃ k, v = path k ∧ j.val + 1 = k.val}
  let below : Set (Vertex n m) := {v | ∃ i, v = base (f i) ∧ j = i.succ}
  have hl : left.ncard ≤ 1 := by
    apply Set.ncard_le_one_iff_subsingleton.mpr
    rintro _ ⟨k,rfl,hk⟩ _ ⟨l,rfl,hl⟩
    exact congrArg path (Fin.ext (by omega))
  have hr : right.ncard ≤ 1 := by
    apply Set.ncard_le_one_iff_subsingleton.mpr
    rintro _ ⟨k,rfl,hk⟩ _ ⟨l,rfl,hl⟩
    exact congrArg path (Fin.ext (hk.symm.trans hl))
  have hb : below.ncard ≤ 1 := by
    apply Set.ncard_le_one_iff_subsingleton.mpr
    rintro _ ⟨k,rfl,hk⟩ _ ⟨l,rfl,hl⟩
    rw [Fin.succ_injective _ (hk.symm.trans hl)]
  have sub : (graph G f).neighborSet (path j) ⊆ left ∪ right ∪ below := by
    intro v hv
    cases v with
    | base x =>
      obtain ⟨i,hi,hx⟩ := (show ∃ i, j = i.succ ∧ x = f i from hv)
      exact Or.inr ⟨i,congrArg base hx,hi⟩
    | pin x b => exact False.elim hv
    | path k =>
      change j.val + 1 = k.val ∨ k.val + 1 = j.val at hv
      exact Or.inl (hv.elim (fun h => Or.inr ⟨k,rfl,h⟩) (fun h => Or.inl ⟨k,rfl,h⟩))
  have h₁ := Set.ncard_union_le (left ∪ right) below
  have h₂ := Set.ncard_union_le left right
  exact (Set.ncard_le_ncard sub).trans (by omega)

theorem degree (h : DegreeBound G d) : DegreeBound (graph G f) (d + 3) := by
  intro v
  cases v with
  | base x => exact base_degree f h x
  | pin x b =>
    refine le_trans ?_ (show 1 ≤ d + 3 by omega)
    exact Set.ncard_le_one_iff_subsingleton.mpr (fun _ hy _ hz => pin_thin G f x b _ _ hy hz)
  | path j => exact (path_degree f G j).trans (by omega)

theorem numbered_degree (h : DegreeBound G d) : DegreeBound (numbered G f) (d + 3) := by
  intro v
  exact (Set.ncard_le_ncard_of_injOn index.symm (fun _ h => h)
    index.symm.injective.injOn).trans (degree f h (index.symm v))

end GI.Recovery.Gadget
