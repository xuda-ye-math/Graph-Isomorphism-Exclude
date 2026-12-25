module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Align.Filter

@[expose] public section

/-!
# Testing membership in the stabilizer of the source span
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.Cut

open Formula Image GI.Position.Batches GI.Position.Batches.Mixed
open GI.RAM.First.Quartic.Inflation.Affine.Mixed.Prime
open GI.RAM.First.Quartic.Inflation.Affine.Mixed.Cover


variable {α β : Type} {Γ : Formula.Context α} {Δ : Formula.Context β} {b : α → Batch}

namespace Surface

variable (h : Surface Γ b)
include h


theorem sourceSpan : Word Γ (fun i => (b i).x.rows (b i).rs) :=
  Span.cyclic h.visible (fun i => (b i).I) h.shown (fun i => (b i).x.N.x) h.visible.seen.source

theorem targetSpan (j : ∀ i, (b i).x.I)
    (u : Shown Γ (fun i => board (b i).x.a) (fun i => (b i).roll.atRow (j i))) :
    Word Γ (fun i => (b i).x.rows ((b i).ts (j i))) :=
  Span.cyclic h.visible _ u (fun i => (b i).x.N.y) h.visible.seen.target

variable (op : UnitRAM.Serves) (hf : ∀ i, Span.Faithful (b i).x)
include op hf

theorem fixed (g : ∀ i, (b i).x.N.A.ambient)
    (hg : Scan.Table Γ (fun i => (b i).x.amb (g i))) :
    Word Γ (fun i => Span.code (b i).x ((b i).fixed (g i))) :=
  Span.correction h.visible.seen op hf _ _ h.sourceSpan h.sourceSpan g hg

theorem allowed (g : ∀ i, (b i).M) (hg : Scan.Table Γ (fun i => (b i).f (g i))) :
    Num Γ (fun i => bit ((b i).ok (g i) = true)) := by
  have w := h.fixed op hf (fun i => (g i).val) hg
  exact Span.present (x := fun i => (b i).x) (s := fun i => (b i).fixed (g i).val) w

theorem ok : Num (Γ.bindFin fun i => (b i).ys.length)
    (fun z => bit ((b z.1).ok ((b z.1).ys.get z.2) = true)) := by
  let n := fun i => (b i).ys.length
  have rows := Atom.Probe.entries (l := fun i => (b i).ys)
    (f := fun i => (b i).f) h.elements h.visible.total
  exact (h.liftFin n).allowed op (fun z => hf z.1)
    (fun z => (b z.1).ys.get z.2) rows

theorem eligible : PermList Γ (fun i => (b i).gs.map (b i).perm) := by
  have m := tableFilter (l := fun i => (b i).ys) (f := fun i => (b i).f)
    (fun i => (b i).ok) h.visible.total h.elements (h.ok op hf)
  exact Word.congr m fun i => congrArg (Codec.permutation _).list.put (b i).filter.symm

end Surface

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.Cut

