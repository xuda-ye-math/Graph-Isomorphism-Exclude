module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Align.Positioned

@[expose] public section

/-!
# Recovering the chosen representative, unit and aligned target
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.Cut

open Formula Image GI.Position.Batches GI.Position.Batches.Mixed
open GI.RAM.First.Quartic.Inflation.Affine.Mixed.Prime
open GI.RAM.First.Quartic.Inflation.Affine.Mixed.Cover


abbrev Ready {α : Type} (Γ : Formula.Context α) (u : α → Hit) :=
  Positioned Γ (fun i => (u i).z)

variable {α β : Type} {Γ : Formula.Context α} {Δ : Formula.Context β} {u : α → Hit}

namespace Ready

variable (h : Ready Γ u)
include h

variable (op : UnitRAM.Serves)
include op

set_option maxHeartbeats 850000 in
theorem chosen : Scan.Table Γ (fun i => (u i).z.b.f (u i).m) := by
  have w := Positioned.flags (z := fun i => (u i).z) h op
  obtain ⟨k,hk,eq⟩ := find_some (l := fun i => (u i).z.b.ys) (q := fun i => (u i).z.accepts)
    h.surface.count w
    (g := fun i => (u i).m) (fun i => ((u i).b.succeeds _ _ _ _ (u i).win).1)
  have rep := Atom.Probe.get (l := fun i => (u i).z.b.ys) (f := fun i => (u i).z.b.f)
    h.surface.elements h.surface.visible.total (i := k) hk
  exact Word.congr rep fun i => by dsimp only; rw [eq i]

theorem unit : Word Γ (fun i => Span.scalar (u i).b.x (Span.value (u i).b.x (u i).c)) := by
  have m := h.probe op (fun i => (u i).m) (chosen h op)
  exact Span.strip (x := fun i => (u i).b.x) (s := fun i => (u i).z.probe (u i).m) m
    (fun i => (u i).c) (fun i => ((u i).b.succeeds _ _ _ _ (u i).win).2)

theorem translation : Scan.Table Γ (fun i => (u i).b.x.amb (u i).offset) :=
  h.offset (fun i => (u i).m) (chosen h op)

theorem target : Word Γ (fun i => (u i).b.x.row (u i).target.val) :=
  Span.target h.surface.visible.seen (fun i => (u i).offset) (fun i => (u i).c)
    (translation h op) (unit h op) (fun i => (u i).target.val) (fun i => (u i).moves)

end Ready

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.Cut

