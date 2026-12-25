module

public import Isomorphism.First.Quartic.Ordinary.RowRecover.Grid

@[expose] public section

/-!
# Verifying the projected table before submitting it

Both finite tests quantify over all row indices, including unattained
images. An empty row set is handled by the same universal quantifier.
-/

noncomputable section

namespace GI.RAM.Quartic.Focus

open Formula First First.Image GI.Faithful GI.Faithful.Linked

variable {α : Type} {Γ : Context α} {d m s k n : α → ℕ}

theorem allPairs (hk : Num Γ k) (P : ∀ a, Fin (k a) → Fin (k a) → Prop)
    (check : ∀ {β : Type} {Δ : Context β} (e : β → α), Inclusion Γ Δ e →
      ∀ i j : ∀ b, Fin (k (e b)), Num Δ (fun b => (i b).val) →
        Num Δ (fun b => (j b).val) → Num Δ (fun b => bit (P (e b) (i b) (j b)))) :
    Num Γ (fun a => bit (∀ i j, P a i j)) := by
  let n := fun z : Σ a, Fin (k a) => k z.1
  apply First.Quartic.LabelScheme.bit_forall (q := fun a i => ∀ j, P a i j) hk
  apply First.Quartic.LabelScheme.bit_forall (q := fun z j => P z.1 z.2 j) (hk.liftFin k)
  exact check (Δ := (Γ.bindFin k).bindFin n) (fun z => z.1.1) ⟨some ∘ some,fun _ _ => rfl⟩ (fun z => z.1.2)
    Sigma.snd ((Num.finIndex Γ k).liftFin n) (Num.finIndex (Γ.bindFin k) n)

variable {G Q : α → Type} [∀ a, Group (G a)] [∀ a, Group (Q a)]
    {R : ∀ a, Numbered (d a) (m a) (G a)}
    {M : ∀ a, Fin (k a) → Fin (k a) → Answer (G a)}

namespace Grid

variable (w : Grid Γ R M)
include w

theorem moves {ρ : ∀ a, RightAction (G a) (Fin (k a))}
    (h : Column Γ R (fun a => (ρ a).toPerm)) :
    Num Γ (fun a => bit (Linked.moves (ρ a) (M a) = true)) := by
  simp only [Linked.moves,List.all_eq_true,List.mem_finRange,forall_true_left,decide_eq_true_eq]
  apply allPairs w.count (fun a i j => ∀ g ∈ samples (M a i j), (ρ a).act i g = j)
  intro β Δ e inc i j hi hj
  have hw := (w.pull e inc.port inc.value).cell i j hi hj
  exact moving (ρ := fun b => ρ (e b)) (h.pull e inc.port inc.value) _ hw i j hi hj

theorem rectangles :
    Num Γ (fun a => bit (Linked.rectangles (R a) (M a) = true)) := by
  let P := fun a (i i' j j' : Fin (k a)) =>
    ∀ g ∈ samples (M a i j), ∀ h ∈ samples (M a i' j), ∀ u ∈ samples (M a i' j'),
      belongs (R a) (M a i j') (g*h⁻¹*u) = true
  simp only [Linked.rectangles,List.all_eq_true,List.mem_finRange,forall_true_left]
  apply allPairs w.count (fun a i i' => ∀ j j', P a i i' j j')
  intro β Δ e inc i i' hi hi'
  have b := w.pull e inc.port inc.value
  apply allPairs b.count (fun a => P (e a) (i a) (i' a))
  intro γ Θ f sub j j' hj hj'
  have c := b.pull f sub.port sub.value
  have h₁ := c.cell (fun a => i (f a)) j (hi.weaken sub) hj
  have h₂ := c.cell (fun a => i' (f a)) j (hi'.weaken sub) hj
  have h₃ := c.cell (fun a => i' (f a)) j' (hi'.weaken sub) hj'
  have h₄ := c.cell (fun a => i (f a)) j' (hi.weaken sub) hj'
  exact rectangle _ _ _ _ c.degree h₁ h₂ h₃ h₄

end Grid

theorem Data.passes
    {t : ∀ a, Input (d a) (m a) (s a) (k a) (n a) (G a) (Q a)}
    (h : Data Γ t) (hw : Word Γ (fun a => matrix (t a) (M a))) :
    Num Γ (fun a => bit ((t a).passes (M a) = true)) := by
  have w := h.projection hw
  apply (bit_and (w.moves h.rowAction) w.rectangles).congr
  intro a
  simp only [Input.passes,validate,Bool.and_eq_true]

end GI.RAM.Quartic.Focus

