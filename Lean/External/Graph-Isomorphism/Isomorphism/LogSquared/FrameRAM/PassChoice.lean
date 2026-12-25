module

public import Isomorphism.LogSquared.FrameRAM.PassSelect

@[expose] public section

/-! # Compile one shared transition on all valid states without enumerating their encodings -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula

variable {α : Type} {Γ : Formula.Context α}

namespace BoundedPass
variable {N B : α → ℕ} {S : α → ℕ → Type}
    (put : ∀ i j, S i j → Bits) (start : ∀ i, S i 0)
    (step : ∀ i (j : Fin (N i)), S i j.val → S i (j.val+1))

def CanStep (Γ : Context α) (N : α → ℕ) (put : ∀ i j, S i j → Bits) : Prop :=
  ∀ {β : Type} {Δ : Context β} {e : β → α}, Inclusion Γ Δ e →
    ∀ (j : ∀ i, Fin (N (e i))) (q : ∀ i, S (e i) (j i).val),
      Num Δ (fun i => (j i).val) → Word Δ (fun i => put (e i) (j i).val (q i)) →
        ∃ r : ∀ i, S (e i) ((j i).val+1), Word Δ (fun i => put (e i) ((j i).val+1) (r i))

theorem uniform (h : CanStep Γ N put) :
    ∃ f : ∀ i (j : Fin (N i)), S i j.val → S i (j.val+1), Law Γ N put f := by
  exact select put (fun i j _ => S i (j.val+1)) (fun _ _ _ r => r) h

theorem finish (hn : Num Γ N) (hi : Word Γ (fun i => put i 0 (start i)))
    (hb : Num Γ B) (small : ∀ i j (q : S i j), (put i j q).length ≤ B i)
    (h : CanStep Γ N put) :
    ∃ r : ∀ i, S i (N i), Word Γ (fun i => put i (N i) (r i)) := by
  obtain ⟨f,u⟩ := uniform put h
  exact ⟨_,run put start f hn hi hb small u⟩

end BoundedPass

end GI.LogSquared.FrameRAM
end
