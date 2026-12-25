module

public import GIReduce.Table.Entries
public import GITheory.Table.Matching
public import GITheory.Table.Independent

@[expose] public section

/-!
# T2. Selecting an alignment from the input

Greedy matching reads only the emptiness bits. A failed search rules out
every group element. A success gives the matched entry lists and their
representatives, without a choice function on cosets.
-/

namespace GI.Tables

/-- The code that constructs an independent coset uses the matrix alone.
The rectangle hypothesis enters only its proof. -/
structure Grid (G : Type) where
  rows : ℕ
  cell : Fin rows → Fin rows → Answer G

namespace Grid

variable {G : Type} [Group G] (t : Grid G)

def edge (i j : Fin t.rows) : Bool := (t.cell i j).isSome

theorem edge_iff (i j : Fin t.rows) : t.edge i j ↔ (entries t.cell i j).Nonempty := by
  rw [edge, entries]
  cases t.cell i j with
  | none => exact iff_of_false (by simp) (fun ⟨_, h⟩ => h)
  | some z => exact iff_of_true rfl ⟨_, mem_rightSet_self _ _⟩

theorem edge_closed (hc : Rectangle (entries t.cell)) : Matching.Closed t.edge := by
  intro i j a b hia hja hjb
  obtain ⟨x, hx⟩ := (t.edge_iff _ _).mp hia
  obtain ⟨y, hy⟩ := (t.edge_iff _ _).mp hja
  obtain ⟨z, hz⟩ := (t.edge_iff _ _).mp hjb
  exact (t.edge_iff _ _).mpr ⟨_, hc hx hy hz⟩

def find : Option (Equiv.Perm (Fin t.rows)) := Matching.walk t.edge (List.finRange t.rows) 1

omit [Group G] in
theorem visits_le : Matching.visits t.edge (List.finRange t.rows) 1 ≤ t.rows ^ 2 := by
  simpa only [List.length_finRange] using Matching.cost t.edge (List.finRange t.rows) 1

theorem failure (hc : Rectangle (entries t.cell)) (h : t.find = none)
    (π : Equiv.Perm (Fin t.rows)) (hx : ∀ i, (entries t.cell i (π i)).Nonempty) :
    False := by
  have hf : Matching.Fits t.edge π := fun i => (t.edge_iff _ _).mpr (hx i)
  obtain ⟨_, hf'⟩ := Matching.complete t.edge (t.edge_closed hc) (π := 1)
    (l := List.finRange t.rows) (fun i hi => False.elim (hi (List.mem_finRange i))) hf
  cases h.symm.trans hf'

structure Assignment where
  σ : Equiv.Perm (Fin t.rows)
  ok : Matching.Fits t.edge σ

def success {σ : Equiv.Perm (Fin t.rows)} (h : t.find = some σ) : t.Assignment where
  σ := σ
  ok := Matching.sound t.edge (l := List.finRange t.rows) (π := 1) h
    (fun i hi => False.elim (hi (List.mem_finRange i)))

namespace Assignment

variable {t : Grid G} (a : t.Assignment)

def matched (i : Fin t.rows) : GeneratorCoset G := (t.cell i (a.σ i)).get (a.ok i)

omit [Group G] in
theorem matched_eq (i : Fin t.rows) : t.cell i (a.σ i) = some (a.matched i) :=
  (Option.some_get (a.ok i)).symm

theorem matched_solutions (i : Fin t.rows) :
    entries t.cell i (a.σ i) = (a.matched i).solutions := by
  rw [entries, a.matched_eq]
  rfl

variable (hc : Rectangle (entries t.cell))

def frame : Frame (entries t.cell) where
  columns := a.σ
  rep i := (a.matched i).rep
  valid i := by
    rw [a.matched_solutions]
    exact mem_rightSet_self _ _
  closed := hc

theorem link_self (i : Fin t.rows) (x : G) :
    (a.frame hc).Link i i x ↔ x ∈ listGroup (a.matched i).generators := by
  change x * (a.matched i).rep ∈ entries t.cell i (a.σ i) ↔ _
  rw [a.matched_solutions]
  exact mul_mem_rightSet _ _ _

end Assignment

end Grid

namespace Input

variable {G : Type} [Group G] (t : Input G)

abbrev grid : Grid G := ⟨t.rows, t.cell⟩

abbrev Assignment := t.grid.Assignment
abbrev edge := t.grid.edge
abbrev find := t.grid.find

def success {σ : Equiv.Perm (Fin t.rows)} (h : t.find = some σ) : t.Assignment :=
  t.grid.success h

theorem visits_le : Matching.visits t.edge (List.finRange t.rows) 1 ≤ t.rows ^ 2 :=
  t.grid.visits_le

theorem failure (h : t.find = none) : t.solutions = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro x hx
  exact t.grid.failure t.compatible.ternary h (t.action.actEquiv x) (fun i => ⟨_, hx i⟩)

end Input

end GI.Tables
