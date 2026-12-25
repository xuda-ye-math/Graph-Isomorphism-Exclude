module

public import GIE.Search.Pins

@[expose] public section

/-! # Self-reduction by retaining a relation of prescribed pairs -/

noncomputable section
namespace GIE.Search

open GI GI.FiniteAlgebra.Transport GIE.Boundary GIE.Pieces GIE.Cores GIE.Closure Equiv GIE.Trees GIE.Arrays GIE.Machine

variable {n b t : ℕ}

variable (u : Room) (P : Pins u.n) (k : ℕ)

def pin (P : Pins n) (k : ℕ) (y : Fin n) : Pins n :=
  fun i j => P i j ∨ (i.val = k ∧ j = y)

def test (y : Fin u.n) := hit u (pin P k y)

def available (y : Fin u.n) := test u P k y ∨ ¬∃ z, test u P k z

theorem some_choice : ∃ y, available u P k y := by
  by_cases h : ∃ y, test u P k y
  · obtain ⟨y,e⟩ := h
    exact ⟨y,.inl e⟩
  · exact ⟨⟨0,u.pos⟩,.inr h⟩

def choose := Machine.first (some_choice u P k)

theorem continues (x : k < u.n) (h : hit u P) : test u P k (choose u P k) := by
  refine (first_hit (some_choice u P k)).resolve_right (not_not.mpr ?_)
  obtain ⟨p,a,f⟩ := h
  refine ⟨p ⟨k,x⟩,p,a,?_⟩
  rintro i j (e|⟨e,rfl⟩)
  · exact f i j e
  · exact congrArg p (Fin.ext e)

def forcedRows : ℕ → Pins u.n
  | 0 => P
  | j+1 => pin (forcedRows j) j (choose u (forcedRows j) j)

theorem forcedRows_hit (a : hit u P) (e : k ≤ u.n) : hit u (forcedRows u P k) := by
  induction k with
  | zero => exact a
  | succ j ih => exact continues u _ j e (ih (Nat.le_of_succ_le e))

theorem include_pins : P ≤ forcedRows u P k := by
  induction k with
  | zero => exact le_rfl
  | succ j ih => exact fun x y h => Or.inl (ih x y h)

theorem filled {x : Fin u.n} (e : x.val < k) : ∃ y, forcedRows u P k x y := by
  induction k with
  | zero => omega
  | succ j ih =>
    rcases (Nat.lt_succ_iff.mp e).eq_or_lt with a|a
    · exact ⟨_,.inr ⟨a,rfl⟩⟩
    · obtain ⟨y,h⟩ := ih a
      exact ⟨y,.inl h⟩

def finish (h : hit u P) := (forcedRows_hit u P u.n h le_rfl).choose

theorem chosen (h : hit u P) : accepts u P (finish u P h) := by
  have e := (forcedRows_hit u P u.n h le_rfl).choose_spec
  exact ⟨e.1,fun x y s => e.2 x y (include_pins u P u.n x y s)⟩

theorem image (h : hit u P) (x y : Fin u.n) :
    forcedRows u P u.n x y ↔ finish u P h x = y := by
  have e : ∀ z, forcedRows u P u.n x z → finish u P h x = z :=
    (forcedRows_hit u P u.n h le_rfl).choose_spec.2 x
  obtain ⟨z,a⟩ := filled u P u.n x.isLt
  exact ⟨e y,fun r => (e z a).symm.trans r ▸ a⟩

open scoped Classical in
def answer := if h : hit u P then some (finish u P h) else none

theorem answer_spec :
    match answer u P with
    | none => ¬hit u P
    | some p => accepts u P p := by
  by_cases h : hit u P
  · simpa [answer,h] using chosen u P h
  · simp [answer,h]

end GIE.Search
