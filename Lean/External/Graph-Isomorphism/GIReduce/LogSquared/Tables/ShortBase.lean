module

public import GIReduce.LogSquared.Tables.ClassAction
public import GITheory.LogSquared.ShortClass.Orbit
public import GITheory.LogSquared.Models.Candidates

@[expose] public section

/-! # Closing the polynomial-order case without recognizing a matrix group -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Star.ShortBase
open GI.Tables GI.LogSquared.Models

variable {T : Type} [Group T]

variable [DecidableEq T] (D : Listing T) (B : ℕ)

def cheap (x : T) : Bool := decide (x ≠ 1 ∧ (conjugates D.elements x).length ≤ B)

def marker := (D.elements.find? (cheap D B)).getD 1

theorem fits (h : ShortClass.Has T B) :
    marker D B ≠ 1 ∧ Nat.card (conjugatesOf (marker D B)) ≤ B := by
  have he : cheap D B (marker D B) = true := by
    unfold marker
    cases e : D.elements.find? (cheap D B) with
    | some t => exact List.find?_some e
    | none =>
      obtain ⟨x,hx,hc⟩ := h
      apply False.elim
      apply List.find?_eq_none.mp e x (D.all x)
      exact decide_eq_true (And.intro hx (by rwa [conjugates_size D.all]))
  have hh := of_decide_eq_true he
  rw [conjugates_size D.all] at hh
  rwa [Nat.card_coe_set_eq]

variable {B} {d E n : ℕ} (τ : RightAction T (Fin n)) (i : Fin n)

variable [Finite T] [IsSimpleGroup T] [Group.IsPerfect T]

def tree (h : ShortClass.Has T B) (he : Nat.card T ≤ E) : Refinement τ i B E where
  last := fixed (action (marker D B)) (points (marker D B) D)
  chain := fixChain D _ (fits D B h).2 _
  stops := (terminal _ D (fits D B h).1).le.trans bot_le
  leaves := by rw [terminal _ D (fits D B h).1,Subgroup.index_bot]; exact he

def within (main : GI.CFSG) (hd : EmbedsSym d T)
    (hc : d^orderPower ≤ B) (he : Nat.card T ≤ E) : Refinement τ i B E :=
  tree D τ i (by
    obtain ⟨x,hx,h⟩ := ShortClass.classified main hd
    exact ⟨x,hx,h.trans hc⟩) he

end GI.LogSquared.Star.ShortBase
end
