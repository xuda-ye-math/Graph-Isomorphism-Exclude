module

public import GIReduce.Bound.Height.Paired.Focus

@[expose] public section

/-!
# Paired diagonal service on arbitrary traces

The cover supplies decidable equality. Run the finite link test
before routing. On failure charge that test, make no requests and
return the empty answer. On success the projected matching procedure
restores the complete shifted equalizer in the given cover.
-/

namespace GI.Faithful.Linked.Paired

open GI.Bound GI.Simple GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame

variable {G Q : Type} [Group G] [Group Q] {d m s k n a e : ℕ}
    (x : Paired d m s k n G Q) {j u : Internal d} {R : Frame j} {F : Frame u}
    {p : Monomial} {r : Tables.Rates} {c : Rules}

variable (ord : ExceptionalOrder.{0} d a) (scope : R.Raised F p e)
    (U : Raised.Budget a p e r c j) (data : x.Displayed F a)
    (T : Tables.Reduction r d) (left right : Perm n)

def checked : R.ShortProgram c (Answer G) :=
  letI := x.faithful.decidableEq
  if h : x.test = true then
    x.focusDispatch T (x.display_options ord scope U data) h left right
  else .charge (x.testFee r.operation) (.done none)

variable (f : R.ShortAnswers c)

theorem checked_reject (h : x.test = false) :
    (x.checked ord scope U data T left right).run f = none ∧
    (x.checked ord scope U data T left right).requests f = [] ∧
    (x.checked ord scope U data T left right).localCost f = x.testFee r.operation := by
  rw [checked]
  rw [dite_eq_right (by simp [h])]
  exact ⟨rfl,rfl,rfl⟩

theorem checked_short : Tables.Compact m ((x.checked ord scope U data T left right).run f) := by
  let := x.faithful.decidableEq
  rw [checked]
  split
  · exact x.focusDispatch_short T _ _ left right f
  intro _ he
  contradiction

theorem checked_exact (h : x.test = true) (ht : T.Correct) (hp : T.Priced)
    (hf : ∀ y ∈ (x.checked ord scope U data T left right).requests f, y.val.Good (f y)) :
    values ((x.checked ord scope U data T left right).run f) = x.B.equalizer left right := by
  let := x.faithful.decidableEq
  rw [checked] at hf ⊢
  rw [dite_eq_left h] at hf ⊢
  exact x.focusDispatch_exact T _ h left right f ht hp hf

theorem checked_priced (hd : 5 ≤ d) (hp : T.Priced) :
    (x.checked ord scope U data T left right).localCost f ≤
      (Raised.comparisonWork a p r).eval (Scales.mk d).F j.measure ∧
    ((x.checked ord scope U data T left right).requests f).length ≤
      (Raised.comparisonCalls a p r).eval (Scales.mk d).P j.measure := by
  let := x.faithful.decidableEq
  rw [checked]
  split
  · exact x.focusDispatch_priced T _ _ left right f hd hp
  refine ⟨?_,Nat.zero_le _⟩
  have hw := (x.display_options ord scope U data).width
  apply (x.test_price r.operation hd hw).trans
  exact (Nat.le_add_right _ _).trans (Monomial.plus_eval _ _ (Scales.mk d).F_pos
    ((by decide : 2 ≤ 16).trans j.min_measure))

end GI.Faithful.Linked.Paired
