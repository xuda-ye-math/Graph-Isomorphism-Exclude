module

public import GITheory.LogSquared.Models.Graphs

@[expose] public section

/-!
# Identification against a supplied quotient table without two-generation
-/

namespace GI.LogSquared.Models
open Matrix GI.ClassicalGroup
open scoped MatrixGroups

variable {T F : Type} [Group T] [Field F]

variable {U : Type} [Group U] [DecidableEq T] [DecidableEq U]
  {u : List T} {v : List U}

def identify (u : List T) (v : List U) : Option (List (T × U)) :=
  (trials u v).find? (test u v)

theorem identify_sound (hu : ∀ x, x ∈ u) (hv : ∀ y, y ∈ v)
    {R : List (T × U)} (hr : identify u v = some R) :
    ∃ e : T ≃* U, read R = ⇑e ∧ back R = ⇑e.symm :=
  (test_iff hu hv R).mp (List.find?_some hr)

theorem identify_none [Finite T] [Finite U] (h : Seeded T)
    (hu : ∀ x, x ∈ u) (hun : u.length = Nat.card T)
    (hv : ∀ x, x ∈ v) (hvn : v.length = Nat.card U) :
    identify u v = none ↔ IsEmpty (T ≃* U) := by
  constructor
  · intro hn
    constructor
    intro e
    obtain ⟨R,hr,ht,_⟩ := trials_complete h e hu hun hv hvn
    exact List.find?_eq_none.mp hn R hr ht
  · intro hn
    cases he : identify u v with
    | none => rfl
    | some R =>
      obtain ⟨e,_⟩ := identify_sound hu hv he
      exact (hn.false e).elim

/-- Saying that this list works against all candidate tables does not entail
that the list of matrix models has been computed. -/
def Complete (u : List T) : Prop :=
  ∀ (U : Type) [Group U] [Finite U] [DecidableEq U] (v : List U),
    (∀ y, y ∈ v) → v.length = Nat.card U →
      (identify u v = none ↔ IsEmpty (T ≃* U))

theorem recognition [Finite T] [IsSimpleGroup T] [Group.IsPerfect T]
    (h : CFSG) (ha : ¬ Simple.NaturalAlternating T)
    (hu : ∀ x, x ∈ u) (hun : u.length = Nat.card T) :
    Cheap T ∨ (Large T ∧ Complete u) := by
  refine (models_and_seed h ha).imp_right ?_
  rintro ⟨hl,hs⟩
  exact ⟨hl, fun _ _ _ _ _ hv hvn => identify_none hs hu hun hv hvn⟩

end GI.LogSquared.Models

