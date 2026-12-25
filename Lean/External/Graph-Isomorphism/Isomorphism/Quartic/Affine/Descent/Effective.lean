module

public import Isomorphism.Quartic.Affine.Descent.Routine
public import GIMachine.Quartic.Affine.Descent.Machine

@[expose] public section

/-!
# Implementing a finite system of local affine instructions

An instruction may specialize its proof to a typed family. Dispatch
itself uses one visible leading bit. Every branch preserves the caller's
registers and operates at the same requested degree and capacity.
-/

namespace GI.RAM.First.Quartic.Inflation.Affine.Descent

open Formula GI.RAM.First.Labels GI.RAM.First.Quartic.LabelStack
open GI.RAM.QuarticProjection GI.RAM.QuarticProjection.Inflation.Linear

def Effective (A : System) : Prop :=
  ∀ {α : Type} (d c : α → ℕ) (x : α → Bits) (j : α → Jump),
    (∀ a, A (d a) (c a) (x a) (j a) []) → ∀ k, Flow k d c x (fun a => (j a).word)

universe v

variable {ι : Type v} {d c : ι → ℕ} {x y : ι → Bits} {j : ι → Jump} {A B : System}

theorem effective_rule (h : Routine d c x (fun a => (j a).word)) :
    Effective (rule d c x j) := by
  intro α e n u a valid k
  choose i he hn hu ha using valid
  rw [funext he,funext hn,funext hu,funext ha]
  exact h i k

theorem effective_prepare (g : Routine d c x y) (h : Effective A) :
    Effective (prepare d c x y A) := by
  intro α e n u a valid k
  choose i he hn hu hv using valid
  rw [funext he,funext hn] at hv
  rw [funext he,funext hn,funext hu]
  exact (g i k).seq (h _ _ _ a hv k)

theorem effective_arrange (g : Transform x y) (h : Effective A) :
    Effective (arrange x y A) := by
  intro α e n u a valid k
  choose i hu hv using valid
  rw [funext hu]
  exact (Flow.word (g i (Restrict.input _))).seq (h _ _ _ a hv k)

theorem effective_either (h : Effective A) (g : Effective B) : Effective (either A B) := by
  intro α e n u a valid k
  let b := fun i => (u i).headD false
  have split (i : α) : b i :: (u i).tail = u i := by
    have v := valid i
    unfold b
    cases eq : u i with
    | nil => rw [eq] at v; exact (show False from v).elim
    | cons => rfl
  refine Flow.congr (x := fun i => b i :: (u i).tail)
    (Flow.branch b ?_ ?_) split (fun _ => rfl)
  · unfold Flow.Only
    apply h
    rintro ⟨i,hi⟩
    have hu := split i
    rw [hi] at hu
    have v := valid i
    rw [← hu] at v
    exact v
  · unfold Flow.Only
    apply g
    rintro ⟨i,hi⟩
    have hu := split i
    rw [hi] at hu
    have v := valid i
    rw [← hu] at v
    exact v

theorem Routine.formula (g : Transform x y) : Routine d c x y := by
  intro α f k
  exact Flow.word (g f (Restrict.input _))

end GI.RAM.First.Quartic.Inflation.Affine.Descent
