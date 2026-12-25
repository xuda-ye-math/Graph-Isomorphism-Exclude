module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Child.Operators

@[expose] public section

/-!
# The induced row algebra on the cyclic space
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.Cut

open Formula Image GI.Position.Batches GI.Position.Batches.Mixed
open GI.RAM.First.Quartic.Inflation.Affine.Mixed.Prime
open GI.RAM.First.Quartic.Inflation.Affine.Mixed.Cover

open GI.RAM.Quartic GI.FiniteAlgebra Module MulOpposite


namespace Batch

variable (b : Batch)

abbrev preserved := preservingRows b.x.N.a b.x.b b.rs

theorem preserved_span : rowSpan (ZMod b.x.B.p) b.preserved =
    (preserving b.x.N.C b.U).toSubmodule :=
  preservingRows_span b.x.N.a b.x.b b.rs b.spans

abbrev lifted := internalRows b.preserved b.preserved_span
abbrev induced := inducedRows b.x.N.a b.x.b b.rs b.spans
abbrev restrict := (restrictHom b.x.N.C b.U).toLinearMap

end Batch

variable {α β : Type} {Γ : Formula.Context α} {Δ : Formula.Context β} {b : α → Batch}

namespace Surface

variable (h : Surface Γ b)
include h


theorem preserved : Archive.Visible Γ (fun i => Standard.coeff (b i).x) (fun i => (b i).preserved) := by
  let l := fun i => (b i).preserved
  let c := fun i => (Standard.scalarCoord (b i).x).tests
  have w := Standard.preserving h.visible.seen _ h.sourceSpan
  have n := Nonunit.basis_width (fun i => (b i).x.N.a) h.visible.seen.m
  exact Archive.visible (Elimination.count (cs := c) (xs := l) w)
    (Elimination.all_rows (cs := c) (xs := l) n w)

theorem lifted : Archive.Visible Γ (fun i c => Standard.coeff (b i).x c.val)
    (fun i => (b i).lifted) :=
  Standard.internal (p := fun i => (b i).x.B.p) (W := fun i => (b i).x.N.C)
    (U := fun i => (preserving (b i).x.N.C (b i).U).toSubmodule)
    (fun i => (b i).preserved_span) h.preserved

theorem restrict (u : ∀ i, preserving (b i).x.N.C (b i).U)
    (hu : Word Γ (fun i => Standard.coeff (b i).x (u i).val)) :
    Word Γ (fun i => (b i).endRow ((b i).restrict (u i))) := by
  let m := fun i => (b i).k
  have w := hu.congr fun _ => Standard.oppositeRow _ _
  exact h.packAt (fun i => (b i).restrict (u i))
    (Span.scalarAt (h.visible.seen.liftFin m) (fun z => op (u z.1).val)
      (fun z => ((b z.1).subBasis z.2).val) (w.liftFin m) h.expandedBasis)

theorem induced : Archive.Visible Γ (fun i => (b i).endRow) (fun i => (b i).induced) := by
  let m := fun i => (b i).lifted.length
  have v := h.lifted
  exact Archive.map (fun i => (b i).lifted) (fun i => (b i).restrict)
    v.count ((h.liftFin m).restrict (fun z => (b z.1).lifted.get z.2) v.entries)

end Surface

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.Cut

