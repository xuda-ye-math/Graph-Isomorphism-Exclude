module

public import GIMachine.First.Affine.Refine.Cosets.Loop

@[expose] public section

/-!
# Capped enumeration of normal sections

These formulas use the actual lower and upper generator lists. The
comparison and the successful list are obtained by the same capped
search. Both generic caps and the canonical split threshold are supported.
-/

namespace GI.RAM.First.Affine.Refine

open Formula GI.Tables.Fixed

variable {α : Type} {Γ : Context α} {d k : α → ℕ}
    {x : (a : α) → ImageTask (d a) (k a)}
    {B U : (a : α) → Node (x a)} {cap : α → ℕ}

theorem small_at (h : Image.Data Γ x) (hb : Image.Given Γ x B) (hu : Image.Given Γ x U)
    (lt : ∀ a, (B a).group < (U a).group) (hc : Num Γ cap) :
    Num Γ (fun a => Image.bit ((B a).width (U a) ≤ cap a)) := by
  have count := Image.Data.count (Cosets.run h hb hu hc)
  apply (Image.bit_not (Image.bit_isZero count)).congr
  intro a
  rw [Cosets.round_eq (B a) (U a) (lt a).le]
  split
  · rename_i le
    rw [Image.bit_true le]
    exact Image.bit_true (Nat.ne_of_gt ((B a).enumerate (U a) (lt a).le).positive)
  · rename_i le
    rw [Image.bit_false le]
    exact Image.bit_false (fun ne => ne rfl)

theorem enumeration_at (h : Image.Data Γ x) (hb : Image.Given Γ x B) (hu : Image.Given Γ x U)
    (lt : ∀ a, (B a).group < (U a).group) (hc : Num Γ cap)
    (le : ∀ a, (B a).width (U a) ≤ cap a) :
    Image.Visible Γ x (fun a => ((B a).enumerate (U a) (lt a).le).reps) := by
  apply Word.congr (Cosets.run h hb hu hc)
  intro a
  dsimp only
  rw [Cosets.round_eq (B a) (U a) (lt a).le,ite_eq_left (le a)]

theorem small (h : Image.Data Γ x) (hb : Image.Given Γ x B) (hu : Image.Given Γ x U)
    (lt : ∀ a, (B a).group < (U a).group) :
    Num Γ (fun a => Image.bit ((B a).width (U a) ≤ SplitWork.threshold (x a))) :=
  small_at h hb hu lt h.bound

theorem enumeration (h : Image.Data Γ x) (hb : Image.Given Γ x B) (hu : Image.Given Γ x U)
    (lt : ∀ a, (B a).group < (U a).group)
    (le : ∀ a, (B a).width (U a) ≤ SplitWork.threshold (x a)) :
    Image.Visible Γ x (fun a => ((B a).enumerate (U a) (lt a).le).reps) :=
  enumeration_at h hb hu lt h.bound le

end GI.RAM.First.Affine.Refine
