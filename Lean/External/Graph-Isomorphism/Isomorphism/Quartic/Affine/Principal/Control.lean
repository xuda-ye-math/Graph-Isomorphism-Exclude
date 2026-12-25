module

public import Isomorphism.Quartic.Affine.Descent.Routine

@[expose] public section

/-!
# Finite dispatch among typed RAM routines

A case is specified by its degree, allowance, input and output.
These four visible quantities are enough to combine procedures whose
proofs use different spaces of mathematical witnesses.
-/

namespace GI.RAM.First.Quartic.Inflation.Affine.Principal

open Formula Image GI.Faithful GI.Vector.Affine
open Descent GI.RAM.Quartic.Aligned.Common GI.RAM.QuarticProjection.Inflation.Linear


namespace Control

abbrev Relation := ℕ → ℕ → Bits → Bits → Prop

def Runs (A : Relation) : Prop :=
  ∀ {α : Type} (d c : α → ℕ) (x y : α → Bits),
    (∀ a, A (d a) (c a) (x a) (y a)) → ∀ k, Flow k d c x y

universe v

def row {ι : Type v} (d c : ι → ℕ) (x y : ι → Bits) : Relation :=
  fun e n u v => ∃ a, e = d a ∧ n = c a ∧ u = x a ∧ v = y a

def either (A B : Relation) : Relation := fun d c w y =>
  match w with
  | [] => False
  | true :: x => A d c x y
  | false :: x => B d c x y

def sequence (A B : Relation) : Relation := fun d c x z =>
  ∃ y, A d c x y ∧ B d c y z

variable {ι : Type v} {d c : ι → ℕ} {x y : ι → Bits} {A B : Relation}

theorem from_routine (h : Routine d c x y) : Runs (row d c x y) := by
  intro α e n u v valid k
  choose i he hn hu hv using valid
  rw [funext he,funext hn,funext hu,funext hv]
  exact h i k

theorem from_formula
    (h : ∀ {α : Type} {Γ : Context α} (f : α → ι),
      Word Γ (fun a => x (f a)) → Word Γ (fun a => y (f a))) :
    Runs (row d c x y) :=
  from_routine fun f _ => Flow.word (h f (Restrict.input _))

theorem Runs.then_do (ha : Runs A) (hb : Runs B) : Runs (sequence A B) := by
  intro α e n u v valid k
  choose w left right using valid
  exact (ha e n u w left k).seq (hb e n w v right k)

theorem Runs.branch (ha : Runs A) (hb : Runs B) : Runs (either A B) := by
  intro α e n u v valid k
  let b := fun a => (u a).headD false
  have split (i : α) : b i :: (u i).tail = u i := by
    have h := valid i
    unfold b
    cases eq : u i with
    | nil => rw [eq] at h; exact (show False from h).elim
    | cons => rfl
  refine Flow.congr (x := fun i => b i :: (u i).tail)
    (Flow.branch b ?_ ?_) split (fun _ => rfl)
  · unfold Flow.Only
    apply ha
    rintro ⟨i,hi⟩
    have hu := split i
    rw [hi] at hu
    have h := valid i
    rw [← hu] at h
    exact h
  · unfold Flow.Only
    apply hb
    rintro ⟨i,hi⟩
    have hu := split i
    rw [hi] at hu
    have h := valid i
    rw [← hu] at h
    exact h

theorem Runs.realize (h : Runs A) (ok : ∀ i, A (d i) (c i) (x i) (y i)) :
    Routine d c x y :=
  fun f k => h _ _ _ _ (fun a => ok (f a)) k

theorem Runs.via (h : Runs A) {B : Relation}
    (ok : ∀ {e n u v}, B e n u v → A e n u v) : Runs B :=
  fun _ _ _ _ valid k => h _ _ _ _ (fun a => ok (valid a)) k

end Control
end GI.RAM.First.Quartic.Inflation.Affine.Principal
