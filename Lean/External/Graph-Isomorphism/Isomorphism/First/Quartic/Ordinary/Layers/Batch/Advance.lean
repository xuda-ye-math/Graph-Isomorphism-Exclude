module

public import Isomorphism.First.Quartic.Ordinary.Layers.Batch.Sweep
public import GIMachine.First.Quartic.LabelScheme.Roster

@[expose] public section

/-!
# One physical step of the suffix scan

A successful component returns a framed value. Skip this frame to
locate its unused tape. On interruption keep the old cursor, so the
unanswered request can be reproduced without storing its bytes.
-/

noncomputable section

namespace GI.Quartic.OrdinaryRAM.Regular.Layers

open GI.RAM GI.RAM.Formula GI.RAM.Quartic.Aligned.Common GI.RAM.First.Image

namespace Batch

def Cells {α : Type} (Γ : Formula.Context α) {n : α → ℕ}
    (l : ∀ i, Fin (n i) → Script) (a : ∀ i, Fin (n i) → Bits) : Prop :=
  ∀ ⦃β : Type⦄ ⦃Δ : Formula.Context β⦄ (f : β → α) (r : Γ.Key → Δ.Key),
    (∀ j i, Δ.val (r j) i = Γ.val j (f i)) →
    ∀ z : ∀ i, Fin (n (f i)), Num Δ (fun i => (z i).val) →
    Plays Δ (fun i => l (f i) (z i)) (fun i => a (f i) (z i))

variable {α : Type} {Γ : Formula.Context α} {n : α → ℕ}
    {l : ∀ i, Fin (n i) → Script} {a : ∀ i, Fin (n i) → Bits}
    {b : α → Bool} {w v : α → Bits}

theorem Cells.pull (cell : Cells Γ l a)
    {β : Type} {Δ : Formula.Context β} (f : β → α) (r : Γ.Key → Δ.Key)
    (he : ∀ j i, Δ.val (r j) i = Γ.val j (f i)) :
    Cells Δ (fun i => l (f i)) (fun i => a (f i)) := by
  intro γ Θ g t hg
  exact cell (f ∘ g) (t ∘ r) (fun j i => (hg _ _).trans (he _ _))

def Cursor.encoded {m : ℕ} {L : Fin m → Script} {B : Bool} {V : Bits}
    (x : Cursor L B V) := Codec.nat.put x.pos ++ x.rest

variable (x : ∀ i, Cursor (l i) (b i) (v i))

theorem parse (hx : Word Γ (fun i => (x i).encoded)) :
    Num Γ (fun i => (x i).pos) ∧ Word Γ (fun i => (x i).rest) :=
  ⟨hx.headField.congr (fun _ => field_zero _ _),
    (hx.afterFields (Num.const Γ 1)).congr (fun _ => First.Restrict.after_one _ _)⟩

theorem turn (cell : Cells Γ l a) (hx : Word Γ (fun i => (x i).encoded))
    (g : ∀ i, (x i).pos < n i) :
    Word Γ (fun i => (x i).next.encoded) := by
  let z := fun i => (⟨(x i).pos,g i⟩ : Fin (n i))
  let t := fun i => (x i).port (g i)
  obtain ⟨hp,hr⟩ := parse x hx
  have step := cell id id (fun _ _ => rfl) z hp
  have seen : Word Γ (fun i => report (a i (z i)) (t i).complete (t i).tail) :=
    step id (fun i => (t i).visit) hr
  have left := Fields.skip_word (seen.drop (Num.const _ 1))
  apply (seen.iteTop hx ((hp.add (Num.const Γ 1)).put.append left)).congr
  intro i
  cases e : (t i).complete with
  | false => rw [(x i).paused (g i) e]; rfl
  | true =>
    obtain ⟨p,u⟩ := (x i).advanced (g i) e
    change Codec.nat.put ((x i).pos + 1) ++
      Fields.skip (Driver.frame (a i (z i)) ++ (t i).tail) = _
    rw [Fields.skip_frame,Cursor.encoded,p,u]

theorem advance (hn : Num Γ n) (cell : Cells Γ l a)
    (hx : Word Γ (fun i => (x i).encoded)) :
    Word Γ (fun i => (x i).next.encoded) := by
  apply cases_word (First.Quartic.LabelScheme.bit_eq_num (parse x hx).1 hn)
  · let f := @Subtype.val α (fun i => (x i).pos = n i)
    apply (hx.reindex f).congr
    intro i
    exact congrArg Cursor.encoded ((x (f i)).stopped (Nat.not_lt.mpr i.property.ge)).symm
  let f := @Subtype.val α (fun i => (x i).pos ≠ n i)
  have hcell := Cells.pull (l := l) (a := a) cell (Δ := Γ.reindex f) f id (fun _ _ => rfl)
  exact turn (Γ := Γ.reindex f) (n := n ∘ f) (l := fun i => l (f i)) (a := fun i => a (f i))
    (b := b ∘ f) (v := v ∘ f) (fun i => x (f i)) hcell (hx.reindex f)
    (fun i => lt_of_le_of_ne (x (f i)).within i.property)

end Batch

end GI.Quartic.OrdinaryRAM.Regular.Layers

