module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Evaluation.Input
public import GIMachine.Quartic.Affine.Spectral.Index
public import GIReduce.Bound.Ordinary.TopPrincipal.Stabilize.RosterBase

@[expose] public section

/-!
# Interface for reading the local regular domains

Each position has a numbered local group. Positions with the same
color use the same list in that group. The full model has no letter
positions, so all its position generators are ordinary swaps.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.EvaluationRAM.Header

open Formula Image GI.RAM.Quartic.Spectral GI.Faithful
open GI.Position.Batches GI.Position.Batches.Mixed GI.Position.Equalizer

variable {α β : Type}

abbrev values (x : Cell) (z : x.X) := (x.D.localList z).map Subtype.val

abbrev Site (Γ : Formula.Context α) (x : α → Cell) (z : ∀ i, (x i).X) :=
  At Γ (fun i => (x i).D.positions) z

abbrev Entry (Γ : Formula.Context α) (x : α → Cell) (z : ∀ i, (x i).X)
    (a : ∀ i, (x i).G) :=
  At Γ (fun i => values (x i) (z i)) a

structure Access (Γ : Formula.Context α) (x : α → Cell) : Prop where
  count : Num Γ (fun i => (x i).D.positions.length)
  copies : ∀ i a b, (x i).Y.color a = (x i).Y.color b →
    values (x i) a = values (x i) b
  same : ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
    ∀ a b : ∀ j, (x (e j)).X, Site Δ (x ∘ e) a → Site Δ (x ∘ e) b →
    Num Δ (fun j => bit ((x (e j)).Y.color (a j) = (x (e j)).Y.color (b j)))
  length : ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
    ∀ z : ∀ j, (x (e j)).X, Site Δ (x ∘ e) z →
    Num Δ (fun j => ((x (e j)).D.localList (z j)).length)
  unit : ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
    ∀ z : ∀ j, (x (e j)).X, Site Δ (x ∘ e) z → Entry Δ (x ∘ e) z (fun _ => 1)
  multiply : ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
    ∀ z : ∀ j, (x (e j)).X, Site Δ (x ∘ e) z → ∀ a b : ∀ j, (x (e j)).G,
    Entry Δ (x ∘ e) z a → Entry Δ (x ∘ e) z b → Entry Δ (x ∘ e) z (fun j => a j * b j)

structure Motion (Γ : Formula.Context α) (x : α → Cell) (g : ∀ i, (x i).Y.ambient) : Prop where
  outer : ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
    ∀ z : ∀ j, (x (e j)).X, Site Δ (x ∘ e) z →
    Site Δ (x ∘ e) (fun j => (g (e j)).val.outer (z j))
  base : ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
    ∀ z : ∀ j, (x (e j)).X, Site Δ (x ∘ e) z →
    Entry Δ (x ∘ e) z (fun j => (g (e j)).val.base (z j))

structure Source (Γ : Formula.Context α) (x : α → Cell) : Prop extends Access Γ x where
  plain : ∀ i a, ¬(x i).Y.letter ((x i).Y.color a)
  generators : ∀ i, (x i).D.ambient = (x i).Y.generating (x i).D.positions (x i).D.localList
  number : Num Γ (fun i => (x i).D.gens.length)
  move : ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
    ∀ g : ∀ j, (x (e j)).binding,
    At Δ (fun j => (x (e j)).D.gens) g →
    Motion Δ (x ∘ e) (fun j => (x (e j)).D.map (g j))

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.EvaluationRAM.Header
