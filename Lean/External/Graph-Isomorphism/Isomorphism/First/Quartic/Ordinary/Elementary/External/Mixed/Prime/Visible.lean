module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Prime.Input
public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Cover.Child

@[expose] public section

/-!
# Shared inputs for the entry, matrix and restoration routines
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.Prime

open Formula Image GI.Position.Equalizer GI.RAM.Quartic
open GI.Faithful GI.Position.Batches.Mixed GI.Primitive Module
open GI.FiniteAlgebra (Coordinates)

variable {α β : Type} {Γ : Context α} {Δ : Context β} {x : α → Job}

structure Visible (Γ : Context α) (x : α → Job) : Prop where
  seen : Seen Γ x
  display : Cover.Input Γ (fun i => (x i).a)
  exposed : EqualizerRAM.Exposed Γ (fun i => (x i).N.R) (fun i => (x i).B.v)
  ordered : ∀ i, Order.HasOrder (x i).a
  bound : Num Γ (fun i => 2^(x i).B.t)
  ambient : PermList Γ (fun i => (x i).N.R.ambient.map (x i).amb)
  colors : Cover.Colors Γ (fun i => (x i).a)

namespace Visible

variable (h : Visible Γ x)
include h

theorem pull (e : β → α) (k : Γ.Key → Δ.Key)
    (he : ∀ j i, Δ.val (k j) i = Γ.val j (e i)) : Visible Δ (x ∘ e) :=
  ⟨h.seen.pull e k he,h.display.pull e k he,h.exposed.pull e k he,fun i => h.ordered (e i),
    h.bound.pull e k he,Word.pull h.ambient e k he,h.colors.pull e k he⟩

theorem reindex (e : β → α) : Visible (Γ.reindex e) (x ∘ e) :=
  h.pull e id (fun _ _ => rfl)

theorem liftFin (l : α → ℕ) : Visible (Γ.bindFin l) (x ∘ Sigma.fst) :=
  h.pull Sigma.fst some (fun _ _ => rfl)

theorem degree : Num Γ (fun i => (x i).N.degree) := h.display.count

theorem width : Num Γ (fun i => (x i).B.b) := h.exposed.width

theorem total : Num Γ (fun i => (x i).a.width) := h.display.width

theorem actual : PermList Γ (fun i => (x i).N.R.actual.map (x i).act) := h.display.actual

end Visible

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.Prime

