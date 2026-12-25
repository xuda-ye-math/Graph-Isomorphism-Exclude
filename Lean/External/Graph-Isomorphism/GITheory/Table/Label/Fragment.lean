module

public import GITheory.Table.Label.Grouping
public import Mathlib.Data.List.ProdSigma

@[expose] public section

/-!
# Refinement by a transversal

A fragment is a parent index paired with a representative of a smaller
subgroup in the label subgroup. It carries the product of that
representative with the parent label. Different pairs give different
fragment labels. The common restriction will subsequently retain a
nonempty set of fragments at each parent.
-/

namespace GI.Tables.Label

variable {H I : Type*} [Group H] {M K P Q : Subgroup H} {l : List H}

structure Reps (P M : Subgroup H) (l : List H) : Prop where
  le : P ≤ M
  nodup : l.Nodup
  inside : ∀ x ∈ l, x ∈ M
  distinct : ∀ ⦃x y⦄, x ∈ l → y ∈ l → Same P x y → x = y
  cover : ∀ x ∈ M, ∃ y ∈ l, Same P y x

theorem Reps.positive (h : Reps P M l) : 1 ≤ l.length := by
  obtain ⟨a,ha,_⟩ := h.cover 1 M.one_mem
  exact List.length_pos_of_mem ha

/-- The old common subgroup is covered by the new common cosets
represented in M. Equivalently K is the product Q M when both lie in K. -/
def Reaches (M K Q : Subgroup H) : Prop := ∀ z ∈ K, ∃ a ∈ M, Same Q a z

namespace Side

variable (L : Side H I) (l : List H)

def fragments : Side H (I × H) :=
  ⟨L.rows ×ˢ l, fun p => p.2 * L.label p.1⟩

theorem fragment_mem (i : I) (a : H) :
    (i,a) ∈ (L.fragments l).rows ↔ i ∈ L.rows ∧ a ∈ l := List.mem_product

theorem fragments_length : (L.fragments l).rows.length = L.rows.length * l.length :=
  List.length_product _ _

variable {l} (hp : Reps P M l)

include hp

theorem fragment_parent (p : I × H) (h : p ∈ (L.fragments l).rows) :
    Same M ((L.fragments l).label p) (L.label p.1) := by
  have hm := hp.inside p.2 ((L.fragment_mem l p.1 p.2).mp h).2
  exact (mul_mem_rightSet _ _ _).mpr hm

theorem fragments_distinct (hl : L.Distinct M) : (L.fragments l).Distinct P := by
  refine ⟨hl.1.product hp.nodup, ?_⟩
  rintro ⟨i,a⟩ ⟨j,b⟩ hi hj he
  obtain ⟨hi',ha⟩ := (L.fragment_mem _ _ _).mp hi
  obtain ⟨hj',hb⟩ := (L.fragment_mem _ _ _).mp hj
  have h : i = j := hl.2 hi' hj' ((L.fragment_parent hp _ hi).symm.trans
    ((he.mono hp.le).trans (L.fragment_parent hp _ hj)))
  subst j
  have hab := hp.distinct ha hb ((Same.post_iff (L.label i)).mp he)
  exact congrArg (Prod.mk i) hab

theorem fragments_common (hm : M ≤ K) (hl : L.Common K) : (L.fragments l).Common K := by
  intro p q ha hb
  have hi := ((L.fragment_mem _ p.1 p.2).mp ha).1
  have hj := ((L.fragment_mem _ q.1 q.2).mp hb).1
  exact ((L.fragment_parent hp p ha).mono hm).trans
    ((hl hi hj).trans ((L.fragment_parent hp q hb).mono hm).symm)

theorem retained [DecidablePred (· ∈ Q)] (hm : M ≤ K) (hq : P ≤ Q) (hr : Reaches M K Q)
    (hl : L.Common K) {u : I × H} (hu : u ∈ (L.fragments l).rows)
    (i : I) (hi : i ∈ L.rows) : ∃ a, (i,a) ∈ ((L.fragments l).fiber Q u).rows := by
  have hi' := ((L.fragment_mem _ u.1 u.2).mp hu).1
  have hk := ((L.fragment_parent hp u hu).mono hm).trans (hl hi' hi)
  obtain ⟨a,ha,he⟩ := hr _ hk
  obtain ⟨b,hb,hb'⟩ := hp.cover a ha
  refine ⟨b, ((L.fragments l).fiber_iff Q _ _).mpr
    ⟨(L.fragment_mem l i b).mpr ⟨hi,hb⟩, ?_⟩⟩
  have h := (((hb'.mono hq).trans he).post (L.label i)).symm
  rw [inv_mul_cancel_right] at h
  exact h

end Side

end GI.Tables.Label
