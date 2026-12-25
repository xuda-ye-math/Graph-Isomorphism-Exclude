module

public import GITheory.LogSquared.ShortClass.Orbit
public import GITheory.LogSquared.Models.Candidates

@[expose] public section

/-!
# Computing a tag from a multiplication table

Minimize the class size directly. Neither the classification constants
nor a model of the listed simple group occur in the comparison.
-/

set_option autoImplicit false
namespace GI.LogSquared.ShortClass
open GI.LogSquared.Models

variable {T : Type} [Group T] [DecidableEq T] (u : List T)

def length (x : T) := (conjugates u x).length

def choose (x : T) : List T → T
  | [] => x
  | y :: l =>
    let z := choose x l
    if y ≠ 1 ∧ length u y ≤ length u z then y else z

theorem valid {x : T} (hx : x ≠ 1) (l : List T) : choose u x l ≠ 1 := by
  induction l with
  | nil => exact hx
  | cons y l ih =>
    rw [choose]
    split
    · rename_i he
      exact he.1
    exact ih

theorem minimal (x : T) {y : T} (hy : y ≠ 1) {l : List T} (h : y ∈ l) :
    length u (choose u x l) ≤ length u y := by
  induction l with
  | nil => contradiction
  | cons z l ih =>
    rw [choose]
    rcases List.mem_cons.mp h with rfl|hm
    · split
      · exact le_rfl
      rename_i he
      exact le_of_not_ge fun hh => he ⟨hy,hh⟩
    split
    · rename_i he
      exact he.2.trans (ih hm)
    exact ih hm

variable [Finite T] [IsSimpleGroup T] [Group.IsPerfect T]

theorem selected (main : CFSG) {d : ℕ} (hd : EmbedsSym d T)
    (hu : ∀ x, x ∈ u) (x : T) : (orbit (choose u x u)).ncard ≤ d ^ degreePower := by
  obtain ⟨y,hy,h⟩ := classified main hd
  apply small main hd
  rw [← conjugates_size hu] at h ⊢
  exact (minimal u x hy (hu y)).trans h

end GI.LogSquared.ShortClass
