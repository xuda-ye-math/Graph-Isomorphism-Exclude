module

public import Isomorphism.SingleExponential.Auxiliary.Layers.Equation
public import Isomorphism.SingleExponential.Auxiliary.History.Motion

@[expose] public section

/-!
# The current algebra and its history coefficients

The stored rows specify the current algebra in common coordinates.
Both coefficient bases come from preimages of the original kernels.
The second endpoint uses the ordering of the opposite common basis.
-/

noncomputable section

namespace GI.RAM.Auxiliary.SingleExponential.HistoryRAM

open Formula First First.Image GI.RAM.Quartic GI.FiniteAlgebra GI.Position.Batches Module MulOpposite
open GI.Auxiliary.Projection GI.Auxiliary.Common GI.Auxiliary.Common.Regular BasisRAM

namespace Equation

variable (k : Equation) (r : k.Ready)

abbrev current := r.2.val.current.2
abbrev firstBasis := (r.2.val.firstBasis k.d).2
abbrev secondBasis := (r.2.val.secondBasis k.d).2
abbrev asCurrent : k.Current := ⟨r.1,r.2.val⟩
abbrev opMap := (opLinearEquiv k.F).toLinearMap.comp r.1.val.toLinearMap

theorem opposite_images (he : k.g.common = k.f.common.map (opLinearEquiv k.F)) :
    columns (k.current r) k.f.common r.1.val.toLinearMap =
      columns (k.current r) k.g.common (k.opMap r) := by
  rw [he,BasisRAM.columns,BasisRAM.columns,matrix,matrix,Elimination.rows,Elimination.rows,
    List.map_map,List.map_map]
  apply congrArg (Codec.nat.list.list.put)
  apply List.map_congr_left
  intro z _
  simp only [Function.comp_apply,axes,Elimination.values,Coordinates.fromBasis,
    List.map_map,Function.comp_def,Basis.coord_apply]
  rfl

end Equation

structure RecordView {α : Type} (Γ : Formula.Context α) (k : α → Equation)
    (r : ∀ i, (k i).Ready) : Prop where
  left : Visible Γ (fun i => (k i).left)
  right : Visible Γ (fun i => (k i).right)
  opposite : ∀ i, (k i).g.common = (k i).f.common.map (opLinearEquiv (k i).F)
  rows : Word Γ (fun i => matrix (k i).f.common (r i).2.val.rows.list)
  unit : Word Γ (fun i => vector (k i).f.common (r i).2.val.target.val)

namespace RecordView

variable {α β : Type} {Γ : Formula.Context α} {Δ : Formula.Context β}
    {k : α → Equation} {r : ∀ i, (k i).Ready} (h : RecordView Γ k r)
include h

theorem weaken {e : β → α} (f : Inclusion Γ Δ e) :
    RecordView Δ (fun j => k (e j)) (fun j => r (e j)) :=
  ⟨h.left.weaken f,h.right.weaken f,fun j => h.opposite (e j),h.rows.weaken f,h.unit.weaken f⟩

theorem reindex (e : β → α) : RecordView (Γ.reindex e) (fun j => k (e j)) (fun j => r (e j)) :=
  h.weaken (e := e) ⟨id,fun _ _ => rfl⟩

theorem liftFin (m : α → ℕ) : RecordView (Γ.bindFin m) (fun j => k j.1) (fun j => r j.1) :=
  h.weaken (e := Sigma.fst) ⟨some,fun _ _ => rfl⟩

theorem chart : Chart Γ k (fun i => (k i).asCurrent (r i)) :=
  ⟨h.left.common,h.rows⟩

theorem current : Nonunit.Visible Γ (fun i => (k i).current (r i)) :=
  h.chart.current

theorem map : Map Γ (fun i => (k i).current (r i)) (fun i => (k i).f.common)
    (fun i => (r i).1.val.toLinearMap) :=
  h.chart.map

theorem opMap : Map Γ (fun i => (k i).current (r i)) (fun i => (k i).g.common)
    (fun i => (k i).opMap (r i)) :=
  ⟨h.map.source,h.right.read.source,h.map.images.congr fun i =>
    (k i).opposite_images (r i) (h.opposite i)⟩

theorem target : Word Γ (fun i => vector ((k i).current (r i)) ((k i).targetUnit (r i)).val) :=
  h.map.back (fun _ => Subtype.val_injective) (fun i => ((k i).targetUnit (r i)).val) h.unit

theorem first : Map Γ (fun i => (k i).firstBasis (r i)) (fun i => (k i).current (r i))
    (fun i => ((k i).leftFamily (r i)).coeff.val.toLinearMap) :=
  h.map.source.embedded (fun i => ((k i).leftFamily (r i)).coeff.toSubmodule)
    (fun i => (r i).2.val.leftRowsOf) (fun i => (r i).2.val.left_span (k i).d)
    (h.map.fiber _ h.left.kernel)

theorem second : Map Γ (fun i => (k i).secondBasis (r i)) (fun i => (k i).current (r i))
    (fun i => ((k i).rightFamily (r i)).coeff.val.toLinearMap) :=
  h.map.source.embedded (fun i => ((k i).rightFamily (r i)).coeff.toSubmodule)
    (fun i => (r i).2.val.rightRowsOf) (fun i => (r i).2.val.right_span (k i).d)
    (h.opMap.fiber _ h.right.kernel)

end RecordView

end GI.RAM.Auxiliary.SingleExponential.HistoryRAM
