module

public import Isomorphism.Quartic.Affine.Induced.Restart

@[expose] public section

/-!
# Branching on the first answer

Only a successful projective reply invokes the scalar solver. Its
answer is shifted on the right by the stored projective witness.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Induced

open Formula GI.Vector.Affine GI.RAM.Quartic.Aligned.Common
open GI.RAM.QuarticProjection.Inflation.Linear

variable {A : Frame.Images} {E : Short.Engine} {a i : ℕ}

private theorem presence_word {G : Type} [Group G] {m : ℕ}
    (u : G →* GI.Faithful.Perm m) (r : Option (GeneratorCoset G)) (w : Bits) :
    (if (Solvable.reply u r).headD false then [true] else [false]) ++ w = r.isSome :: w := by
  cases r <;> rfl

theorem presence {α : Type} {Γ : Context α} (z : α → Principal.Final a i)
    (h : Word Γ (fun t => pending A E (z t))) :
    Word Γ (Flow.tagged (fun t => (first A E (z t)).isSome) (fun t => pending A E (z t))) := by
  have hr : Word Γ (fun t => Solvable.reply (z t).u (first A E (z t))) :=
    (Fields.split (w := fun t => (z t).input) h).2
  apply Word.congr ((hr.iteTop (Word.bit _ true) (Word.bit _ false)).append h)
  exact fun t => presence_word (z t).u (first A E (z t)) (pending A E (z t))

theorem complete (A : Frame.Images) (E : Short.Engine) (digits : Digit.Runs i E) :
    Descent.Routine (fun z : Principal.Final a i => z.d) (fun z => z.cap)
      (pending A E) (ending A E a i).output := by
  intro α z k
  let ok := fun t => (first A E (z t)).isSome
  have hw := presence (A := A) (E := E) z (Restrict.input (pending A E ∘ z))
  refine Flow.seq (Flow.word hw) (Flow.branch ok ?_ ?_)
  · let β := {t // ok t = true}
    let s : β → Success A E a i := fun t =>
      ⟨z t.val,(first A E (z t.val)).get t.property,(Option.some_get _).symm⟩
    let call := (digits (fun t => (s t).digit) (k+1)).framed (fun t => (s t).keep)
    exact Flow.seq (Flow.word (Success.restart s (Restrict.input _)))
      (call.seq (Flow.word (Success.restore s (Restrict.input _))))
  unfold Flow.Only
  apply Flow.word
  apply (Word.bit _ false).congr
  intro t
  have hz : first A E (z t.val) = none := by
    have h : (first A E (z t.val)).isSome = false := t.property
    cases he : first A E (z t.val) with
    | none => rfl
    | some b => rw [he] at h; contradiction
  exact (empty (z t.val) hz).symm

end GI.RAM.First.Quartic.Inflation.Affine.Induced
