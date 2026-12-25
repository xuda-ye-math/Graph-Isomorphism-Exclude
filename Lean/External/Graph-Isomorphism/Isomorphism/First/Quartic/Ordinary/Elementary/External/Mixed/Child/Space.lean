module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Align.Eligible
public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Canonical.Convert
public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Canonical.Preserving

@[expose] public section

/-!
# Transfer between the cyclic space and its parent
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.Cut

open Formula Image GI.Position.Batches GI.Position.Batches.Mixed
open GI.RAM.First.Quartic.Inflation.Affine.Mixed.Prime
open GI.RAM.First.Quartic.Inflation.Affine.Mixed.Cover

open GI.RAM.Quartic GI.FiniteAlgebra Module MulOpposite


namespace Batch

variable (b : Batch)

abbrev k := b.rs.length
abbrev subBasis : Basis (Fin b.k) (ZMod b.x.B.p) b.U := b.x.N.spaceBasis b.roll b.i
abbrev rows := Coordinates.fromBasis b.subBasis
abbrev cols := Coordinates.fromBasis (rowEndBasis b.subBasis)
abbrev row (v : b.U) := Elimination.row b.rows.tests v
abbrev endRow (T : RowEnd (ZMod b.x.B.p) b.U) := Elimination.row b.cols.tests T
abbrev operation (T : RowEnd (ZMod b.x.B.p) b.U) :=
  Elimination.rows b.rows.tests (b.rows.gens.map T.unop)

theorem extendsAt (j : Fin b.k) : (b.subBasis j).val = b.rs.get j :=
  rowsBasis_apply _ b.spans (b.x.N.R.cyclic_spec b.I b.x.N.D b.x.b b.x.N.x).2.1 j

theorem expanded : b.rows.gens.map b.U.subtype = b.rs := by
  change ((List.finRange b.k).map b.subBasis).map b.U.subtype = b.rs
  rw [List.map_map]
  have h : ⇑b.U.subtype ∘ b.subBasis = b.rs.get := funext b.extendsAt
  rw [h]
  exact List.map_get_finRange _

end Batch

variable {α β : Type} {Γ : Formula.Context α} {Δ : Formula.Context β} {b : α → Batch}

namespace Surface

variable (h : Surface Γ b)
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

end Surface

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.Cut

