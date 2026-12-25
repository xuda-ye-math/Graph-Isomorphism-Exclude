module

public import GIMachine.First.Quartic.TerminalPad.Lookup
public import GIMachine.First.Quartic.LowerOps.Transport
public import GIReduce.Table.Label.Marked

@[expose] public section

/-!
# Padding one cell of a point comparison

Two marks select an existing rectangular entry. When both marks are
absent, compute and compress the full transporter of the two points.
Exactly one mark yields the empty answer.
-/

noncomputable section

namespace GI.RAM.First.Quartic.TerminalPad

open GI.Tables GI.Tables.Label Formula Image Restriction
open GI.Faithful (Numbered)

variable {α : Type} {Γ : Context α} {d s : α → ℕ} {G H I J : α → Type}
    [∀ a, Group (H a)] {M K : ∀ a, Subgroup (H a)}

section

variable {R : ∀ a, Numbered (d a) (s a) (H a)}
    {n : α → ℕ} {ρ : ∀ a, RightAction (H a) (Fin (n a))}
    (x y : ∀ a, Fin (n a))

theorem unmarked (h : LabelScheme.Actions Γ R ρ)
    (hx : Num Γ (fun a => (x a).val)) (hy : Num Γ (fun a => (y a).val)) :
    Word Γ (fun a => Restriction.cell (R a) (shrink (R a) (transporter (R a) (ρ a) (x a) (y a)))) := by
  have ht := LowerOps.transport R ρ (a := x) (b := y) h.size h.degree h.columns hx hy
  apply (Restrict.compact_word h.size ht).congr
  intro a
  rw [Restrict.compactBits, Restrict.compact_project]
  rfl

end

variable [∀ a, Group (G a)] {W : ∀ a, Numbered (d a) (s a) (G a)}
    (S : ∀ a, Fixed.Scope (W a) (H a)) (P : ∀ a, Point (M a) (K a))
    (L : ∀ a, Side (H a) (I a)) (B : ∀ a, Side (H a) (J a))
    (c : ∀ a, Grid (H a) (I a) (J a)) (x y : ∀ a, Fin (P a).size)

theorem padded_cell (h : LabelScheme.Actions Γ (fun a => (S a).base) (fun a => (P a).action))
    (ho : Num Γ (fun a => (P a).atPoint.val))
    (hr : Word Γ (fun a => rect (S a).base (L a) (B a) (c a)))
    (hx : Num Γ (fun a => (x a).val)) (hy : Num Γ (fun a => (y a).val)) :
    Word Γ (fun a => Restriction.cell (S a).base ((P a).pad (S a) (L a) (B a) (c a) (x a) (y a))) := by
  obtain ⟨hl,hb,hc⟩ := read_rect hr
  obtain ⟨left,i⟩ := locate P L x h ho hl hx
  obtain ⟨right,j⟩ := locate P B y h ho hb hy
  let X := fun a => (P a).lookup (L a) (x a) = none
  let Y := fun a => (P a).lookup (B a) (y a) = none
  apply cases_word (bit_and left right)
  · let e := @Subtype.val α (fun a => X a ∧ Y a)
    have ht := unmarked (fun b => x (e b)) (fun b => y (e b))
      (h.pull (Δ := Γ.reindex e) e id (fun _ _ => rfl)) (hx.reindex e) (hy.reindex e)
    apply ht.congr
    intro b
    rw [Point.pad, b.property.1, b.property.2]
  · let e := @Subtype.val α (fun a => ¬ (X a ∧ Y a))
    apply cases_word ((bit_and (bit_not left) (bit_not right)).reindex e)
    · let f := @Subtype.val {a // ¬ (X a ∧ Y a)} (fun b => ¬ X (e b) ∧ ¬ Y (e b))
      obtain ⟨u,hu,eu⟩ := i (e ∘ f) (fun b => b.property.1)
      obtain ⟨v,hv,ev⟩ := j (e ∘ f) (fun b => b.property.2)
      have ht := Restriction.cell_word (i := u) (j := v) (h.size.reindex (e ∘ f))
        ((side_count hb).reindex (e ∘ f)) (hc.reindex (e ∘ f)) hu hv
      apply ht.congr
      intro b
      dsimp only [e, f, Function.comp_apply] at eu ev ⊢
      rw [Point.pad, eu b, ev b]
    · apply (Word.bit _ false).congr
      intro b
      have h₁ := b.val.property
      have h₂ := b.property
      dsimp only [X,Y,e] at h₁ h₂
      rw [Point.pad]
      cases h₃ : (P b.val.val).lookup (L b.val.val) (x b.val.val) <;>
        cases h₄ : (P b.val.val).lookup (B b.val.val) (y b.val.val)
      · exact (h₁ ⟨h₃,h₄⟩).elim
      · rfl
      · rfl
      · exact (h₂ ⟨by simp [h₃],by simp [h₄]⟩).elim

end GI.RAM.First.Quartic.TerminalPad
