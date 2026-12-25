module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Child.Product
public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Budget.Fields

@[expose] public section

/-!
# Extracting the canonical rows of a kernel test
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.Cut

open Formula Image GI.Position.Batches GI.Position.Batches.Mixed
open GI.RAM.First.Quartic.Inflation.Affine.Mixed.Prime
open GI.RAM.First.Quartic.Inflation.Affine.Mixed.Cover

open GI.RAM.Quartic GI.FiniteAlgebra Module MulOpposite

open GI.Position.BudgetTest

namespace Batch

variable (b : Batch) (r : b.rowType)

abbrev goodRows := GI.Position.Batches.Context.Corrections.listedKernel b.gs b.trimMap r
abbrev terms := b.E.kernelTerms b.x.N.a b.x.b b.rs b.spans b.gs b.trimMap r
abbrev slotBasis := rowEndBasis b.subBasis
abbrev retainedRows := canonicalBasisRows (b.terms r) b.slotBasis

theorem covers (g : b.eligible) : g ∈ b.gs :=
  b.x.N.D.listEligible_complete b.x.B.e b.x.N.a b.x.b b.rs b.ys b.spans b.all g

abbrev coeffBasis :=
  b.E.rowBasis b.x.N.a b.x.b b.rs b.spans b.subBasis b.gs b.covers b.trimMap r

theorem coeffAt (j : Fin (b.coeffBasis r).1) :
    ((b.coeffBasis r).2 j).val = (b.retainedRows r).get j :=
  rowsBasis_apply (b.retainedRows r)
    ((canonical_correct (b.terms r) b.slotBasis).2.1.trans
      (b.E.kernelTerms_span b.x.N.a b.x.b b.rs b.spans b.gs b.covers b.trimMap r))
    (canonical_correct (b.terms r) b.slotBasis).2.2 j

end Batch

variable {α β : Type} {Γ : Formula.Context α} {Δ : Formula.Context β} {b : α → Batch}

namespace Surface

variable (h : Surface Γ b)
include h


variable (op : UnitRAM.Serves) (hf : ∀ i, Span.Faithful (b i).x)
include op hf
variable (budget : Budget) (r : ∀ i, (b i).rowType)
    (hr : Word Γ (fun i => (b i).rowWord (r i)))
include budget hr

set_option maxHeartbeats 550000 in
theorem keep : PermList Γ (fun i => ((b i).goodRows (r i)).map (b i).perm) := by
  let n := fun i => (b i).gs.length
  have l := h.eligible op hf
  have a := Atom.Probe.entries (l := fun i => (b i).gs) (f := fun i => (b i).perm) l h.visible.total
  have t := budget.accepts (h.liftFin n) (fun z => r z.1) (fun z => (b z.1).gs.get z.2)
    (hr.liftFin n) a
  exact tableFilter (l := fun i => (b i).gs) (f := fun i => (b i).perm)
    (fun i => GI.Position.BudgetTest.accepts (b i).testMap (r i)) h.visible.total l t

omit h op hf budget hr in
theorem writeRows (s : ∀ i, List (RowEnd (ZMod (b i).x.B.p) (b i).U))
    (w : Archive.Visible Γ (fun i => (b i).endRow) s) :
    Word Γ (fun i => Elimination.rows (b i).cols.tests (s i)) := by
  have t := Elimination.map_rows (p := fun i => (b i).x.B.p)
    (V := fun i => RowEnd (ZMod (b i).x.B.p) (b i).U)
    (cs := fun i => (b i).cols.tests) (l := s) (fun _ => id)
    w.count w.entries
  exact t.congr fun i => congrArg (Elimination.rows (b i).cols.tests) (List.map_id _)

theorem terms : Word Γ (fun i => Elimination.rows (b i).cols.tests ((b i).terms (r i))) := by
  let l := fun i => (b i).goodRows (r i)
  have w := h.products op hf l (h.keep op hf budget r hr)
  exact writeRows (b := b) (fun i => (b i).products (l i)) w

theorem canonical : Word Γ (fun i => Elimination.rows (b i).cols.tests
    ((b i).retainedRows (r i))) :=
  Standard.canonical (fun i => (b i).slotBasis) h.visible.seen.prime (h.k.mul h.k)
    (fun i => (b i).terms (r i)) (h.terms op hf budget r hr)

end Surface

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.Cut

