module

public import GIReduce.Table.Subset.Solver

@[expose] public section

/-!
# Keeping an invariant subfamily of rows

An unused row adds no condition when sent to another unused row.
Crossing the boundary is forbidden. This padding preserves rectangle
closure and does not introduce any additional intersection calls.
-/

namespace GI.Tables.Subset

open GI.FiniteAlgebra.Transport GI.Position.Batches.Coupling

variable {G X : Type*} [Group G] (s : List G) (P : X → Prop) [DecidablePred P]

def pad (c : Cells G (Subtype P)) : Cells G X := fun i j =>
  if hi : P i then
    if hj : P j then c ⟨i,hi⟩ ⟨j,hj⟩ else none
  else if P j then none else whole s

variable (c : Cells G (Subtype P))

theorem pad_color {i j : X} {g : G} (h : g ∈ meaning (pad s P c) i j) : P i ↔ P j := by
  by_cases hi : P i
  · by_cases hj : P j
    · exact iff_of_true hi hj
    · simp only [meaning,pad,dite_eq_left hi,dite_eq_right hj] at h
      exact False.elim h
  · by_cases hj : P j
    · simp only [meaning,pad,dite_eq_right hi,ite_eq_left hj] at h
      exact False.elim h
    · exact iff_of_false hi hj

theorem pad_active {i j : X} (hi : P i) (hj : P j) :
    meaning (pad s P c) i j = meaning c ⟨i,hi⟩ ⟨j,hj⟩ := by
  simp only [meaning,pad,dite_eq_left hi,dite_eq_left hj]

theorem pad_dummy (hs : listGroup s = ⊤) {i j : X} (hi : ¬ P i) (hj : ¬ P j) :
    meaning (pad s P c) i j = Set.univ := by
  simp only [meaning,pad,dite_eq_right hi,ite_eq_right hj,whole_correct hs]

theorem pad_good (hs : listGroup s = ⊤) (h : Rectangle (meaning c)) :
    Rectangle (meaning (pad s P c)) := by
  intro i i' j j' g a b hg ha hb
  have h₁ := pad_color _ _ _ hg
  have h₂ := pad_color _ _ _ ha
  have h₃ := pad_color _ _ _ hb
  by_cases hi : P i
  · have hj := h₁.mp hi
    have hi' := h₂.mpr hj
    have hj' := h₃.mp hi'
    rw [pad_active _ _ _ hi hj] at hg
    rw [pad_active _ _ _ hi' hj] at ha
    rw [pad_active _ _ _ hi' hj'] at hb
    rw [pad_active _ _ _ hi hj']
    exact h hg ha hb
  · have hj' : ¬ P j' := fun e => hi (h₁.mpr (h₂.mp (h₃.mpr e)))
    rw [pad_dummy _ _ _ hs hi hj']
    exact Set.mem_univ _

variable {ρ : RightAction G X} (σ : RightAction G (Subtype P))
    (he : ∀ i g, (σ.act i g).val = ρ.act i.val g)

include he in
theorem pad_exact (hs : listGroup s = ⊤) :
    Matches ρ (meaning (pad s P c)) = Matches σ (meaning c) := by
  have hv (i : Subtype P) (g : G) :
      meaning (pad s P c) i.val (ρ.act i.val g) = meaning c i (σ.act i g) := by
    rw [← he]
    exact pad_active _ _ _ i.property (σ.act i g).property
  ext g
  constructor
  · intro h i
    rw [← hv]
    exact h _
  · intro h i
    by_cases hi : P i
    · exact (hv ⟨i,hi⟩ g).symm ▸ h ⟨i,hi⟩
    have hj : ¬ P (ρ.act i g) := by
      intro e
      have h' := (σ.act ⟨ρ.act i g,e⟩ g⁻¹).property
      rw [he] at h'
      exact hi (by simpa using h')
    rw [pad_dummy _ _ _ hs hi hj]
    exact Set.mem_univ _

def Solver.restrict (A : Solver ρ) (hs : listGroup s = ⊤) : Solver σ where
  run c := A.run (pad s P c)
  bound := A.bound
  exact c h f := (A.exact (pad s P c) (pad_good _ _ _ hs h) f).trans (pad_exact _ _ _ _ he hs)
  count c f := A.count (pad s P c) f
  short c f := A.short (pad s P c) f

end GI.Tables.Subset
