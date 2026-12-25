module

public import GITheory.LogSquared.Models.TryField

@[expose] public section

/-!
# Selecting a sized central cover or certifying polynomial order
-/

namespace GI.LogSquared.Models
open Matrix GI.ClassicalGroup
open scoped MatrixGroups

variable {T F : Type} [Group T] [Field F]

open PowerCode

variable [DecidableEq T] {u : List T}

abbrev Answer (n : ℕ) := (j : Trial n) × Tag (Word j.val.p j.val.a) j.val.m

def attempt (u : List T) (j : Trial u.length) : Option (Answer u.length) :=
  (tryField u j).map fun t => ⟨j,t⟩

def scan (u : List T) : Option (Answer u.length) :=
  (parameters u.length).attach.findSome? (attempt u)

theorem selected {a : Answer u.length} (hs : scan u = some a) :
    tryField u a.1 = some a.2 := by
  unfold scan at hs
  generalize (parameters u.length).attach = l at hs
  induction l with
  | nil => simp at hs
  | cons j l ih =>
    cases h : tryField u j with
    | none => exact ih (by simpa [List.findSome?,attempt,h] using hs)
    | some t =>
      have he : (⟨j,t⟩ : Answer u.length) = a := by
        simpa [List.findSome?,attempt,h] using hs
      rw [← he]
      exact h

theorem scan_none (h : scan u = none) (j : Trial u.length) :
    tryField u j = none := by
  have hj := List.mem_attach (parameters u.length) j
  unfold scan at h
  generalize (parameters u.length).attach = l at hj h
  induction l with
  | nil => simp at hj
  | cons i l ih =>
    cases he : tryField u i with
    | some t => simp [List.findSome?,attempt,he] at h
    | none =>
      rcases List.mem_cons.mp hj with rfl|hj
      · exact he
      exact ih hj (by simpa [List.findSome?,attempt,he] using h)

theorem scan_spec [Finite T] [IsSimpleGroup T] [Group.IsPerfect T]
    (h : CFSG) (ha : ¬ Simple.NaturalAlternating T)
    (hu : ∀ x, x ∈ u) (hun : u.length = Nat.card T) :
    match scan u with
    | none => Cheap T
    | some a => Verified u a.1 a.2 := by
  cases he : scan u with
  | some a => exact try_sound hu a.1 (selected he)
  | none =>
    rcases try_complete h ha hu hun with hc|⟨j,t,ht⟩
    · exact hc
    rw [scan_none he j] at ht
    contradiction

end GI.LogSquared.Models

