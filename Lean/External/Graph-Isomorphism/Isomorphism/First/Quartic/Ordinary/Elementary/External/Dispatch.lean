module

public import GIMachine.Quartic.Affine.Nonprincipal.Result
public import GIMachine.Quartic.Affine.Seed.Input
public import GIMachine.Quartic.Aligned.Common.Fields

@[expose] public section

/-!
# Unpacking a first-section report in a fixed ordered action
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Data

open Formula Image GI.Faithful GI.Vector.Affine GI.RAM.Quartic

variable {α : Type} {Γ : Context α} {p d m : α → ℕ} [∀ a, Fact (p a).Prime]
    {P : α → Type} [∀ a, Fintype (P a)]
    {M : ∀ a, GI.Vector.Affine.Frame.{0,0,0} (p a) (P a) (d a)}
    {u : ∀ a, (M a).G →* Perm (m a)} {x : ∀ a, Job (M a)}
    (h : Data Γ u x)

open GI.RAM.Quartic.Aligned.Common Nonprincipal

private theorem finalField {γ : Type} {Δ : Context γ} {v : γ → Bits}
    (ht : Word Δ (fun i => Driver.frame (v i))) : Word Δ v := by
  exact (Fields.first_word ht).congr fun i =>
    (congrArg Fields.first (List.append_nil (Driver.frame (v i))).symm).trans
      (Fields.first_frame (v i) [])

variable (z : ∀ i, (x i).Reply ⊕ (x i).Seed)
    (hz : Word Γ (fun i => dispatch (u i) (z i)))

include hz

theorem seedFlag : Num Γ (fun i => bit ((z i).isRight = true)) := by
  apply Word.congr (hz.iteTop (Num.const Γ 1).ones (Num.const Γ 0).ones)
  intro i
  dsimp only
  cases z i with
  | inl => rw [Sum.isRight_inl,bit_false Bool.false_ne_true]; rfl
  | inr => rw [Sum.isRight_inr,bit_true rfl]; rfl

theorem firstHit (y : ∀ i, (x i).Reply) (hy : ∀ i, z i = .inl (y i)) :
    Word Γ (fun i => Solvable.reply (u i) (y i).answer) := by
  apply finalField
  apply (hz.drop (Num.const Γ 1)).congr
  intro i
  rw [hy]
  rfl

include h

theorem firstSeed (v : ∀ i, Descent.View (M i) (u i))
    (w : ∀ i, (x i).Seed) (hw : ∀ i, z i = .inr (w i)) :
    Seed.Input Γ u x w := by
  have t : Word Γ (fun i => seedBytes (u i) (w i)) := by
    apply (hz.drop (Num.const Γ 1)).congr
    intro i
    rw [hw]
    rfl
  unfold seedBytes at t
  obtain ⟨lo,r⟩ := Fields.split t
  obtain ⟨hi,g⟩ := Fields.split r
  exact ⟨fun i => ⟨v i⟩,h.degree,h.perms,lo,hi,finalField g⟩

end GI.RAM.First.Quartic.Inflation.Affine.Data
