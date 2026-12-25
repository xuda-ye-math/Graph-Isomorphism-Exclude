module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Child.Induced
public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Align.Normalized

@[expose] public section

/-!
# The ordered products spanning the test algebra
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.Cut

open Formula Image GI.Position.Batches GI.Position.Batches.Mixed
open GI.RAM.First.Quartic.Inflation.Affine.Mixed.Prime
open GI.RAM.First.Quartic.Inflation.Affine.Mixed.Cover

open GI.RAM.Quartic GI.FiniteAlgebra Module MulOpposite


namespace Batch

variable (b : Batch)

abbrev motion (g : b.eligible) : RowEnd (ZMod b.x.B.p) b.U := (b.E.lift g).val

abbrev term (q : b.eligible × RowEnd (ZMod b.x.B.p) b.U) :=
  b.motion q.1 * q.2

abbrev products (l : List b.eligible) :=
  b.E.testTerms b.x.N.a b.x.b b.rs b.spans l

end Batch

variable {α β : Type} {Γ : Formula.Context α} {Δ : Formula.Context β} {b : α → Batch}

namespace Surface

variable (h : Surface Γ b)
include h


variable (op : UnitRAM.Serves) (hf : ∀ i, Span.Faithful (b i).x)
include op hf

theorem liftAt (g : ∀ i, (b i).eligible) (hg : Scan.Table Γ (fun i => (b i).perm (g i)))
    (v : ∀ i, (b i).U) (hv : Word Γ (fun i => (b i).x.row (v i).val)) :
    Word Γ (fun i => (b i).x.row (((b i).motion (g i)).unop (v i)).val) := by
  have w := Span.move h.visible.seen (fun i => (g i).val)
    (fun i => (b i).E.coeff (g i)) hg (h.normalized op hf g hg) (fun i => (v i).val) hv
  exact w.congr fun i => congrArg (b i).x.row ((b i).E.lift_apply (g i) (v i)).symm

theorem product (g : ∀ i, (b i).eligible) (hg : Scan.Table Γ (fun i => (b i).perm (g i)))
    (T : ∀ i, RowEnd (ZMod (b i).x.B.p) (b i).U) (hT : Word Γ (fun i => (b i).endRow (T i))) :
    Word Γ (fun i => (b i).endRow ((b i).term (g i,T i))) := by
  let n := fun i => (b i).k
  let v := fun z : Σ i, Fin (n i) => ((b z.1).motion (g z.1)).unop ((b z.1).subBasis z.2)
  have s := h.liftFin n
  have hv := s.liftAt op (fun z => hf z.1) (fun z => g z.1) (hg.liftFin n)
    (fun z => (b z.1).subBasis z.2) h.expandedBasis
  have w := s.eval (fun z => T z.1) (hT.liftFin n) v (s.contract v hv)
  exact h.packAt _ (s.expand (fun z => (T z.1).unop (v z)) w)

set_option maxHeartbeats 500000 in
theorem products (l : ∀ i, List (b i).eligible)
    (hl : PermList Γ (fun i => (l i).map (b i).perm)) :
    Archive.Visible Γ (fun i => (b i).endRow) (fun i => (b i).products (l i)) := by
  let n := fun i => (l i).length
  let m := fun z : Σ i, Fin (n i) => (b z.1).induced.length
  have hg := Atom.Probe.entries (l := l) (f := fun i => (b i).perm) hl h.visible.total
  have v := h.induced
  have w := ((h.liftFin n).liftFin m).product op (fun z => hf z.1.1)
    (fun z => (l z.1.1).get z.1.2) (hg.liftFin m)
    (fun z => (b z.1.1).induced.get z.2) (v.liftFin n).entries
  exact Archive.product l (fun i => (b i).induced) (fun i => (b i).term)
    (Atom.Probe.count (l := l) (f := fun i => (b i).perm) hl) v.count w

end Surface

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.Cut

