module

public import Isomorphism.Quartic.Affine.Nonprincipal.Backend
public import GIMachine.Quartic.Affine.Nonprincipal.Result

@[expose] public section

/-!
# Dispatch after finding the first visible section

The zero branch has a complete framed answer. In the other branch
the remaining word is exactly the perfect-section subroutine input.
Both branches retain the original packet after the new fields.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Nonprincipal

open Formula Descent

variable {i : ℕ} (z : NonprincipalCase i)

def tag : Bool :=
  match (z.x.first z.hs z.noOrigin).out with
  | .inl _ => false
  | .inr _ => true

def body : Bits :=
  match (z.x.first z.hs z.noOrigin).out with
  | .inl r => Driver.frame (Solvable.reply z.u r.answer) ++ z.input
  | .inr w => seedBytes z.u w ++ z.input

theorem wire :
    dispatch z.u (z.x.first z.hs z.noOrigin).out ++ z.input = tag z :: body z := by
  unfold tag body
  cases (z.x.first z.hs z.noOrigin).out <;> rfl

theorem route {α : Type} {Γ : Context α} (f : α → NonprincipalCase i)
    (h : Word Γ (fun a => (f a).input)) :
    Word Γ (fun a => tag (f a) :: body (f a)) := by
  have hd : Data Γ (M := fun a => (f a).M) (fun a => (f a).u) (fun a => (f a).x) :=
    Data.read (Labels.readNat h).2
  have hw := first hd (fun a => (f a).view) (fun a => (f a).hs) (fun a => (f a).noOrigin)
  exact (hw.append h).congr fun a => wire (f a)

variable (b : Backend i)

theorem answered (ht : tag z = false) :
    body z = Driver.frame (b.result z) ++ z.input := by
  unfold tag at ht
  unfold body Backend.result Backend.run
  cases he : (z.x.first z.hs z.noOrigin).out with
  | inl _ => rfl
  | inr _ => rw [he] at ht; contradiction

theorem pending (ht : tag z = true) :
    ∃ w : z.x.Seed, body z = PerfectCase.input ⟨z,w⟩ ∧
      b.result z = Solvable.reply z.u (b.finish ⟨z,w⟩).answer := by
  unfold tag at ht
  unfold body Backend.result Backend.run
  cases he : (z.x.first z.hs z.noOrigin).out with
  | inl _ => rw [he] at ht; contradiction
  | inr w => exact ⟨w,rfl,rfl⟩

end GI.RAM.First.Quartic.Inflation.Affine.Nonprincipal
