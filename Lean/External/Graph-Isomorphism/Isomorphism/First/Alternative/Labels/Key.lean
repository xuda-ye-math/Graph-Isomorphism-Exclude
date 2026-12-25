module

public import Isomorphism.First.Alternative.Labels.Number
public import Isomorphism.First.Alternative.Labels.Level

@[expose] public section

/-!
# Recovering the terminal owner key from the faithful payload

The first field counts the blocks, the second gives the degree,
and each remaining field gives one zero-based owner. The relation
and labels agree with the canonical terminal, including its exact
choice of quotient numbering.
-/

noncomputable section

namespace GI.RAM.FrameTable.Labels

open Formula GI.Service

theorem numbered_eq {d : ℕ} {x : Faithful.Input d} (P : Partition x.domain) :
    numbered (Quotient.mk P.r) = Promotion.key P.cell := by
  rw [Promotion.key,owners,fields_cons]
  change Codec.nat.put P.points.length ++
    (Codec.nat.put (List.ofFn (fun i => (P.cell i).val)).length ++
      fields (List.ofFn (fun i => (P.cell i).val))) = _
  rw [List.length_ofFn]

theorem key_word {α : Type} {Γ : Context α} {d : α → ℕ} {x : ∀ a, Faithful.Input (d a)}
    {P : ∀ a, Partition (x a).domain} (h : Source Γ x)
    (hr : Grid Γ (fun a => (P a).r.r)) :
    Word Γ (fun a => Promotion.key (P a).cell) := by
  let f := fun a => Quotient.mk (P a).r
  have he : Grid Γ (fun a i j => f a i = f a j) :=
    hr.congr fun _ _ _ => ⟨Quotient.sound,Quotient.exact⟩
  exact (numbered_word h.degree (f := f) he).congr fun a => numbered_eq (P a)

end GI.RAM.FrameTable.Labels

namespace GI.RAM.FrameTable.Promotion

open Formula Labels

theorem labels {α : Type} {Γ : Context α} {d : α → ℕ} {x : ∀ z, Faithful.Input (d z)}
    (hd : ∀ z, 5 ≤ d z) (hs : ∀ z, 1 < (x z).degree)
    (h : Word Γ (fun z => (x z).payload.encode)) :
    Word Γ (fun z => key (Faithful.terminal (hd z) (x z) (hs z)).cell) := by
  have src : Source Γ x := h
  exact key_word src (P := fun z =>
    (x z).domain.terminal (x z).cover.generators (x z).cover.generated)
    (terminal_grid src fun z => Nat.lt_trans Nat.zero_lt_one (hs z))

end GI.RAM.FrameTable.Promotion
