module

public import GIReduce.Table.One.Generators

@[expose] public section

/-!
# Alignments with prescribed outer permutations

A row permutation is recorded in the same direction as the outer
coordinate of the wreath product. The column assignment is its inverse.
Read only the emptiness bits until an assignment has passed the test.
-/

set_option autoImplicit false
namespace GI.LogSquared.Star
open GI.Tables

variable {G : Type} [Group G] (t : Grid G)

abbrev Perm (t : Grid G) := Equiv.Perm (Fin t.rows)
abbrev Product (t : Grid G) := Wreath G (Fin t.rows)

def admit (π : Perm t) : Option t.Assignment :=
  if h : ∀ i, t.edge i (π⁻¹ i) = true then some ⟨π⁻¹,h⟩ else none

def allowed (l : List (Perm t)) : List t.Assignment := l.filterMap (admit t)

omit [Group G] in
theorem allowed_length (l : List (Perm t)) : (allowed t l).length ≤ l.length :=
  List.length_filterMap_le _ _

omit [Group G] in
theorem allowed_outer {l : List (Perm t)} {a : t.Assignment} (h : a ∈ allowed t l) :
    a.σ⁻¹ ∈ l := by
  obtain ⟨π,hπ,he⟩ := List.mem_filterMap.mp h
  unfold admit at he
  split at he
  · cases he
    simpa only [inv_inv] using hπ
  contradiction

theorem allowed_complete {l : List (Perm t)} {π : Perm t} (hπ : π ∈ l)
    (h : ∀ i, (entries t.cell i (π⁻¹ i)).Nonempty) :
    ∃ a ∈ allowed t l, a.σ⁻¹ = π := by
  have hv : ∀ i, t.edge i (π⁻¹ i) = true := fun i => (t.edge_iff _ _).mpr (h i)
  refine ⟨⟨π⁻¹,hv⟩, List.mem_filterMap.mpr ⟨π,hπ,?_⟩, inv_inv _⟩
  rw [admit,dite_eq_left hv]

def outerGroup {n : ℕ} (G : Type) [Group G] (W : Subgroup (Equiv.Perm (Fin n))) :=
  W.comap (Wreath.projection G (Fin n))

def Covers (l : List (Perm t)) (W : Subgroup (Perm t)) : Prop :=
  ∀ π, π ∈ l ↔ π ∈ W

end GI.LogSquared.Star
