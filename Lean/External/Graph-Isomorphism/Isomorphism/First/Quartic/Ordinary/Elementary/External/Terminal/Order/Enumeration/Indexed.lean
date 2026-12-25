module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Roster.Run

@[expose] public section

/-!
# An indexed presentation of a mixed cell

Both kinds of positions have a local group. The extra bit selects
the even permutations or the full permutation group on a color class.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.EvaluationRAM.Header

open Formula Image GI.RAM.Quartic.Spectral GI.Faithful
open GI.Position.Batches GI.Position.Batches.Mixed GI.Position.Equalizer

variable {α β : Type} {Γ : Formula.Context α} {Δ : Formula.Context β} {e : β → α} {x : α → Cell}

structure Indexed (Γ : Formula.Context α) (x : α → Cell) : Prop extends Access Γ x where
  letter : ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
    ∀ z : ∀ j, (x (e j)).X, Site Δ (x ∘ e) z →
    Num Δ (fun j => bit ((x (e j)).Y.letter ((x (e j)).Y.color (z j))))
  generators : ∀ i, (x i).D.ambient = (x i).Y.generating (x i).D.positions (x i).D.localList
  number : Num Γ (fun i => (x i).D.gens.length)
  move : ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
    ∀ g : ∀ j, (x (e j)).binding,
    At Δ (fun j => (x (e j)).D.gens) g →
    Motion Δ (x ∘ e) (fun j => (x (e j)).D.map (g j))

theorem Indexed.weaken (h : Indexed Γ x) (inc : Inclusion Γ Δ e) :
    Indexed Δ (x ∘ e) where
  toAccess := h.toAccess.weaken inc
  letter j := h.letter (chain inc j)
  generators i := h.generators (e i)
  number := h.number.weaken inc
  move j := h.move (chain inc j)

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.EvaluationRAM.Header
