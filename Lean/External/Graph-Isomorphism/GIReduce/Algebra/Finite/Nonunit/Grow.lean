module

public import GIReduce.Algebra.Finite.Centralizer
public import GIReduce.Algebra.Finite.Scalar.Carries
public import GITheory.Algebra.Finite.Nonunit.Twist

@[expose] public section

/-!
# Growing a maximal commuting space

Taking a row outside the old span from its centralizer preserves
pairwise commutation. On stabilization the span equals a subalgebra,
so intermediate closures and minimal polynomial tests are unnecessary.
-/

noncomputable section

namespace GI.FiniteAlgebra.Nonunit

open Module

variable {K B : Type*} [Field K] [DecidableEq K] [Ring B] [Algebra K B] {n : ℕ}
  (b : Basis (Fin n) K B)

def Abelian (s : List B) := ∀ x ∈ s, ∀ y ∈ s, x*y = y*x

def center (K : Type*) [Field K] [Algebra K B] (s : List B) :=
  Subalgebra.centralizer K (Set.range s.get)

omit [DecidableEq K] in
theorem center_iff (s : List B) (x : B) : x ∈ center K s ↔ ∀ y ∈ s, y*x = x*y := by
  simp only [center,Subalgebra.mem_centralizer_iff,Set.mem_range,← List.mem_iff_get]

def candidate (s : List B) : Option B :=
  let a := Coordinates.fromBasis b
  let _ := a.decEq
  (centralRows b s.get).find? (fun x => decide (reduceRows s a.tests x ≠ 0))

theorem candidate_some {s : List B} {x : B} (h : candidate b s = some x) :
    x ∈ center K s ∧ x ∉ rowSpan K s := by
  have hm := row_mem (K := K) (List.mem_of_find?_eq_some h)
  rw [(centralRows_correct b s.get).2.2] at hm
  have he := List.find?_some h
  simp only [decide_eq_true_eq] at he
  exact ⟨hm,fun hx => he
    ((Transport.reduceRows_iff (Coordinates.fromBasis b) s x).mpr hx)⟩

theorem candidate_none (s : List B) (h : candidate b s = none) :
    (center K s).toSubmodule ≤ rowSpan K s := by
  rw [center,← (centralRows_correct b s.get).2.2]
  apply Submodule.span_le.mpr
  intro x hx
  apply (Transport.reduceRows_iff (Coordinates.fromBasis b) s x).mp
  by_contra he
  let _ := (Coordinates.fromBasis b).decEq
  exact List.find?_eq_none.mp h x hx (decide_eq_true he)

def grow : ℕ → List B → List B
  | 0,s => s
  | m+1,s =>
    match candidate b s with
    | none => s
    | some x => grow m (x::s)

theorem grow_spec (m : ℕ) (s : List B) (hs : Abelian s) (hh : n ≤ finrank K (rowSpan K s) + m) :
    let t := grow b m s
    t.length ≤ s.length + m ∧ Abelian t ∧ (center K t).toSubmodule ≤ rowSpan K t := by
  let _ := Module.Finite.of_basis b
  induction m generalizing s with
  | zero =>
    have he : rowSpan K s = ⊤ := by
      apply Submodule.eq_of_le_of_finrank_le le_top
      rw [finrank_top,finrank_eq_card_basis b,Fintype.card_fin]
      exact hh
    rw [grow]
    exact ⟨le_rfl,hs,fun x _ => he.symm ▸ Submodule.mem_top⟩
  | succ m ih =>
    rw [grow]
    cases h : candidate b s with
    | none => exact ⟨Nat.le_add_right _ _,hs,candidate_none b s h⟩
    | some x =>
      obtain ⟨hx,hv⟩ := candidate_some b h
      have ha : Abelian (x::s) := by
        intro y hy z hz
        rcases List.mem_cons.mp hy with rfl|hy' <;> rcases List.mem_cons.mp hz with rfl|hz'
        · rfl
        · exact ((center_iff _ _).mp hx _ hz').symm
        · exact (center_iff _ _).mp hx _ hy'
        · exact hs y hy' z hz'
      have hl : rowSpan K s < rowSpan K (x::s) := by
        refine lt_of_le_not_ge (Submodule.span_mono fun _ h => List.mem_cons_of_mem _ h) ?_
        exact fun h => hv (h (row_mem List.mem_cons_self))
      have hd := Submodule.finrank_lt_finrank_of_lt hl
      obtain ⟨hn,ht⟩ := ih (x::s) ha (by omega)
      rw [List.length_cons] at hn
      exact ⟨by dsimp only; omega,ht⟩

def roster : List B := grow b n []

theorem roster_spec :
    (roster b).length ≤ n ∧ Abelian (roster b) ∧
      (center K (roster b)).toSubmodule ≤ rowSpan K (roster b) := by
  simpa only [roster,List.length_nil,zero_add] using
    grow_spec b n [] (by simp [Abelian]) (Nat.le_add_left _ _)

end GI.FiniteAlgebra.Nonunit
