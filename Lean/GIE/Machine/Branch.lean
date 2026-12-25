module

public import GIE.Machine.Routine
public import GIMachine.First.Image.Conditional

@[expose] public section

/-! # Branching a callable program on a polynomial-time predicate -/

namespace GIE.Machine

open GI GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Labels GI.RAM.First.Image
open GI.LogSquared.Feedback

universe u

variable {ι : Type u} {d : ι → ℕ} {x y : ι → Bits} {k : ℕ}

def Condition (x : ι → Bits) (P : ι → Prop) : Prop :=
  ∀ {α : Type} {Γ : Context α} (f : α → ι), Word Γ (fun a => x (f a)) →
    Num Γ (fun a => bit (P (f a)))

theorem flag {α : Type} {Γ : Context α} {P : α → Prop} [DecidablePred P]
    (h : Num Γ (fun a => bit (P a))) : Word Γ (fun a => [decide (P a)]) := by
  apply cases_word h
  · exact (Word.bit _ true).congr fun a => by simp [a.property]
  · exact (Word.bit _ false).congr fun a => by simp [a.property]

theorem Routine.branch (P : ι → Prop) (test : Condition x P)
    (yes : Routine k (fun a : Subtype P => d a.val) (fun a => x a.val) (fun a => y a.val))
    (no : Routine k (fun a : {i // ¬P i} => d a.val) (fun a => x a.val) (fun a => y a.val)) :
    Routine k d x y := by
  classical
  let raw (i : ι) := decide (P i) :: x i
  have hp : Transform x raw := fun f h => (flag (test f h)).append h
  have hx : Transform raw x := fun f h => (h.drop (Num.const _ 1)).congr fun _ => rfl
  obtain ⟨p,a,b,hp'⟩ := yes.pre (x := fun a => raw a.val) (hx.pull (@Subtype.val _ P))
  obtain ⟨q,c,e,hq'⟩ := no.pre (x := fun a => raw a.val) (hx.pull (@Subtype.val _ (fun i => ¬P i)))
  let N i := (raw i).length
  have H : Paid N d (fun i => LogSquaredBudget a b (N i) (d i)) :=
    ⟨a,b,fun _ => le_rfl⟩
  have J : Paid N d (fun i => LogSquaredBudget c e (N i) (d i)) :=
    ⟨c,e,fun _ => le_rfl⟩
  obtain ⟨a',b',fee⟩ := (Paid.const N d 1).add (H.add J)
  refine Routine.pre ?_ hp
  refine ⟨.branch (.top 0) p q,a',b',?_⟩
  intro i s hs clean
  by_cases h : P i
  · exact (RunsTo.choose_yes (by simp [Test.eval,raw,h]) (hp' ⟨i,h⟩ s hs clean)).mono
      ((Nat.add_le_add_left (Nat.le_add_right _ _) 1).trans (fee i))
  · exact (RunsTo.choose_no (by simp [Test.eval,raw,h]) (hq' ⟨i,h⟩ s hs clean)).mono
      ((Nat.add_le_add_left (Nat.le_add_left _ _) 1).trans (fee i))

end GIE.Machine
