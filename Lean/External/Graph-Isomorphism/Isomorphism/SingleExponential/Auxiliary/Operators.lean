module

public import Isomorphism.SingleExponential.Auxiliary.Ready
public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Child.Product

@[expose] public section

/-!
# Coefficients, lifts and products on the cyclic span

All operations use the original ordered subspace basis. The displayed
span allows the same row conversions on any context extension, including
the rounds of matrix-algebra saturation.
-/

noncomputable section

namespace GI.RAM.Auxiliary.SingleExponential.Mixed.View

open Formula First First.Image First.Quartic.Inflation
open First.Quartic.Inflation.Affine.Mixed
open GI.Position.Batches GI.Position.Batches.Mixed Prime Cover Cut
open GI.RAM.Quartic GI.FiniteAlgebra Module MulOpposite

variable {α β : Type} {Γ : Formula.Context α} {Δ : Formula.Context β} {b : α → Batch}

section

variable (h : View Γ b)
include h

theorem k : Num Γ (fun i => (b i).k) :=
  Elimination.count (cs := fun i => (b i).x.r.tests) (xs := fun i => (b i).rs) h.sourceSpan

theorem width : Num Γ (fun i => (b i).rows.tests.length) :=
  Nonunit.basis_width (fun i => (b i).subBasis) h.k

theorem basis : Word Γ (fun i => Elimination.rows (b i).rows.tests (b i).rows.gens) :=
  Nonunit.basis_rows (fun i => (b i).subBasis) h.visible.seen.prime h.k

theorem expanded : Word Γ (fun i => (b i).x.rows ((b i).rows.gens.map (b i).U.subtype)) :=
  h.sourceSpan.congr fun i => congrArg (b i).x.rows (b i).expanded.symm

theorem expand (v : ∀ i, (b i).U) (hv : Word Γ (fun i => (b i).row (v i))) :
    Word Γ (fun i => (b i).x.row (v i).val) :=
  Nonunit.push (fun i => (b i).U.subtype) (fun i => (b i).x.r) (fun i => (b i).subBasis)
    h.visible.seen.prime (RestoreRAM.width h.visible.seen) h.k h.expanded v hv

theorem contract (v : ∀ i, (b i).U) (hv : Word Γ (fun i => (b i).x.row (v i).val)) :
    Word Γ (fun i => (b i).row (v i)) :=
  Nonunit.pull (fun i => (b i).U.subtype) (fun i => (b i).x.r) (fun i => (b i).subBasis)
    h.visible.seen.prime (RestoreRAM.width h.visible.seen) h.k h.expanded
    (fun _ => Subtype.val_injective) v hv

end

section

variable (h : View Γ b)
include h

variable (T : ∀ i, RowEnd (ZMod (b i).x.B.p) (b i).U)

theorem pack (hw : Word Γ (fun i => (b i).operation (T i))) :
    Word Γ (fun i => (b i).endRow (T i)) := by
  let _ : ∀ i, FiniteDimensional (ZMod (b i).x.B.p) (b i).U :=
    fun i => Module.Finite.of_basis (b i).subBasis
  exact Standard.pack (fun i => (b i).subBasis) h.visible.seen.prime h.k T hw

theorem unpack (hw : Word Γ (fun i => (b i).endRow (T i))) :
    Word Γ (fun i => (b i).operation (T i)) := by
  let _ : ∀ i, FiniteDimensional (ZMod (b i).x.B.p) (b i).U :=
    fun i => Module.Finite.of_basis (b i).subBasis
  exact Standard.unpack (fun i => (b i).subBasis) h.visible.seen.prime h.k T hw

theorem packAt (hw : Word (Γ.bindFin (fun i => (b i).k)) (fun z =>
    (b z.1).x.row ((T z.1).unop ((b z.1).subBasis z.2)).val)) :
    Word Γ (fun i => (b i).endRow (T i)) := by
  let n := fun i => (b i).k
  have f := (h.liftFin n).contract (fun z => (T z.1).unop ((b z.1).subBasis z.2)) hw
  exact h.pack T (Standard.columns (W := fun i => (b i).U) (fun i => (b i).subBasis) h.k
    (fun i => (b i).rows.tests) (fun i => (T i).unop) f)

theorem eval (hw : Word Γ (fun i => (b i).endRow (T i)))
    (v : ∀ i, (b i).U) (hv : Word Γ (fun i => (b i).row (v i))) :
    Word Γ (fun i => (b i).row ((T i).unop (v i))) :=
  Operators.eval (fun i => (b i).rows) (fun i => (b i).rows.tests)
    (fun i => (T i).unop) v h.visible.seen.prime h.width h.width h.basis (h.unpack T hw) hv

theorem atBasis (j : ∀ i, Fin (b i).k) (hj : Num Γ (fun i => (j i).val)) :
    Word Γ (fun i => (b i).row ((b i).subBasis (j i))) :=
  Nonunit.basis_row (fun i => (b i).subBasis) j h.visible.seen.prime h.k hj

theorem expandedBasis : Word (Γ.bindFin fun i => (b i).k) (fun z =>
    (b z.1).x.row ((b z.1).subBasis z.2).val) := by
  let n := fun i => (b i).k
  have p := h.liftFin n
  exact p.expand (fun z => (b z.1).subBasis z.2) (p.atBasis Sigma.snd (Num.finIndex Γ n))

end

section

variable (h : View Γ b)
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

end

section

variable (h : View Γ b)
include h

theorem identity (g : ∀ i, (b i).eligible)
    (hg : Scan.Table Γ (fun i => (b i).perm (g i))) :
    Num Γ (fun i => bit (g i = 1)) := by
  have hn := h.visible.total
  have p := bit_isZero (hg.distance_num (Scan.Table.identity hn) hn)
  exact p.congr fun i => congrArg bit (propext ((b i).one (g i)))

theorem normalized (g : ∀ i, (b i).eligible)
    (hg : Scan.Table Γ (fun i => (b i).perm (g i))) :
    Word Γ (fun i => Span.scalar (b i).x (Span.value (b i).x ((b i).E.coeff (g i)))) := by
  apply cases_word (h.identity g hg)
  · have one := (Span.exposed h.visible.seen h.faithful).one
    apply (one.reindex Subtype.val).congr
    intro i
    rw [i.property]
    exact congrArg (fun c => Span.scalar (b i.val).x (Span.value (b i.val).x c))
      (b i.val).E.identity.symm
  · let e := @Subtype.val α (fun i => g i ≠ 1)
    have w := Span.correction h.visible.seen UnitRAM.serves h.faithful _ _
      h.sourceSpan h.sourceSpan (fun i => (g i).val) hg
    exact Span.strip (x := fun i => (b (e i)).x)
      (s := fun i => (b (e i)).fixed (g (e i)).val) (w.reindex e)
      (fun i => (b (e i)).E.coeff (g (e i))) (fun i => (b (e i)).fixes _ i.property)

end

section

variable (h : View Γ b)
include h

theorem liftAt (g : ∀ i, (b i).eligible) (hg : Scan.Table Γ (fun i => (b i).perm (g i)))
    (v : ∀ i, (b i).U) (hv : Word Γ (fun i => (b i).x.row (v i).val)) :
    Word Γ (fun i => (b i).x.row (((b i).motion (g i)).unop (v i)).val) := by
  have w := Span.move h.visible.seen (fun i => (g i).val)
    (fun i => (b i).E.coeff (g i)) hg (h.normalized g hg) (fun i => (v i).val) hv
  exact w.congr fun i => congrArg (b i).x.row ((b i).E.lift_apply (g i) (v i)).symm

end

variable (h : View Γ b)
include h

theorem motion (g : ∀ i, (b i).eligible)
    (hg : Scan.Table Γ (fun i => (b i).perm (g i))) :
    Word Γ (fun i => (b i).endRow ((b i).motion (g i))) := by
  let n := fun i => (b i).k
  exact h.packAt _ ((h.liftFin n).liftAt (fun z => g z.1) (hg.liftFin n)
    (fun z => (b z.1).subBasis z.2) h.expandedBasis)

theorem one : Word Γ (fun i => (b i).endRow 1) :=
  h.packAt _ h.expandedBasis

theorem multiply (x y : ∀ i, RowEnd (ZMod (b i).x.B.p) (b i).U)
    (hx : Word Γ (fun i => (b i).endRow (x i)))
    (hy : Word Γ (fun i => (b i).endRow (y i))) :
    Word Γ (fun i => (b i).endRow (x i * y i)) := by
  let n := fun i => (b i).k
  let d := h.liftFin n
  have p := d.eval (fun z => x z.1) (hx.liftFin n) (fun z => (b z.1).subBasis z.2)
    (d.atBasis Sigma.snd (Num.finIndex Γ n))
  have q := d.eval (fun z => y z.1) (hy.liftFin n)
    (fun z => (x z.1).unop ((b z.1).subBasis z.2)) p
  exact h.packAt _ (d.expand _ q)

end GI.RAM.Auxiliary.SingleExponential.Mixed.View
