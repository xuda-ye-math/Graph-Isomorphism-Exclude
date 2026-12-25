module

public import GIMachine.Quartic.Affine.Spectral.Moves

@[expose] public section

/-!
# The selected line number in every elementary slot

The size test is performed before requesting either projector. The
one-dimensional branch returns true without invoking the split.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Data

open Formula GI.Faithful GI.Vector.Affine GI.RAM.Quartic GI.FiniteAlgebra Image
open GI.Vector.Coordinates.Decompose.Effective GI.RAM.Quartic.Spectral

variable {α : Type} {Γ : Context α} {m : α → ℕ}
variable {p d : α → ℕ} [∀ a, Fact (p a).Prime] {P : α → Type} [∀ a, Fintype (P a)]
    {M : ∀ a, GI.Vector.Affine.Frame.{0,0,0} (p a) (P a) (d a)}
    {u : ∀ a, (M a).G →* Perm (m a)} {x : ∀ a, Job (M a)} (h : Data Γ u x)
    (v : ∀ a, Descent.View (M a) (u a)) (C : ∀ a, (M a).Chief)
    (j : ∀ a, (C a).otherSlots)
    (lo : PermList Γ (fun a => ((C a).lower (j a).val).gens.map (u a)))
    (hi : PermList Γ (fun a => ((C a).upper (j a).val).gens.map (u a)))

variable [∀ a, Nontrivial (M a).V]
    (g : ∀ a, (M a).G) (hg : Scan.Table Γ (fun a => u a (g a)))

include h v lo hi hg

private theorem testLine_large (ha : ∀ a, 2 ≤ (C a).nativeDim (j a).val)
    {i k : ∀ a, Fin ((C a).lineCount (j a))}
    (hi' : Num Γ (fun a => (i a).val)) (hk : Num Γ (fun a => (k a).val)) :
    Num Γ (fun a => bit ((C a).testLine (j a) (g a) (i a) (k a) = true)) := by
  let r := fun a => (C a).atPlane (j a) (ha a) (i a)
  let s := fun a => (C a).atPlane (j a) (ha a) (k a)
  have hr : Num Γ (fun a => (r a).val) := hi'.congr fun a => by simp [r,Frame.Chief.atPlane]
  have hs : Num Γ (fun a => (s a).val) := hk.congr fun a => by simp [s,Frame.Chief.atPlane]
  apply (h.planeMoves v C j ha lo hi g hg (i := r) (k := s) hr hs).congr
  intro a
  rw [Frame.Chief.testLine,dite_eq_left (ha a)]

theorem testLine {i k : ∀ a, Fin ((C a).lineCount (j a))}
    (hi' : Num Γ (fun a => (i a).val)) (hk : Num Γ (fun a => (k a).val)) :
    Num Γ (fun a => bit ((C a).testLine (j a) (g a) (i a) (k a) = true)) := by
  let good := fun a => 2 ≤ (C a).nativeDim (j a).val
  have size := h.slotSize v C (fun a => (j a).val) lo hi
  have flag : Num Γ (fun a => bit (good a)) := by
    apply ((Num.const Γ 2).iteLe size (Num.const _ 1) (Num.const _ 0)).congr
    intro a
    by_cases h : good a <;> simp [bit,show (2 ≤ (C a).nativeDim (j a).val) = good a from rfl,h]
  apply cases_word (P := good) flag
  · let e := @Subtype.val α good
    exact ((h.reindex e).testLine_large (fun z => v (e z)) (fun z => C (e z))
      (fun z => j (e z)) (Word.reindex lo e) (Word.reindex hi e)
      (fun z => g (e z)) (Word.reindex hg e) (fun z => z.property)
      (i := fun z => i (e z)) (k := fun z => k (e z)) (hi'.reindex e) (hk.reindex e)).ones
  · apply (Word.const _ (ones 1)).congr
    intro z
    dsimp only
    rw [Frame.Chief.testLine,dite_eq_right z.property]
    simp [bit]

end GI.RAM.First.Quartic.Inflation.Affine.Data

