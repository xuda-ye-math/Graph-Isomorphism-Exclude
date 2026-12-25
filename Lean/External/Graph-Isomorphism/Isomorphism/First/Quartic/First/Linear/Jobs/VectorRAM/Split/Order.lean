module

public import GIReduce.Bound.Enumeration.Ordinary.Cells
public import GIReduce.Bound.Enumeration.Ordinary.Actions
public import Isomorphism.First.Quartic.First.Linear.Jobs.VectorRAM.Split.Channels
public import Isomorphism.First.Quartic.Ordinary.Layers.Batch.Square

@[expose] public section

/-!
# The row-major order and the nested list codec

Labels occur in orbit order. The block system itself is indexed by a
finite ordinal, which need not be the order used by the attachment.
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

variable {cellPower : ℕ} [GI.Enumeration.Cells cellPower]

namespace GI.Quartic.Large.Linear.Jobs.VectorRAM.Split

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.Faithful.Ordinary.Frame.Enumeration GI.Tasks
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular
open GI.Quartic.OrdinaryRAM.Regular.Layers
open scoped IsMulCommutative GI.Faithful.Layer.Slice

namespace Scene

variable (x : Scene)

abbrev roster := Script.labels x.A x.S x.base
theorem length : x.roster.length = x.b :=
  (Script.labels_length x.A x.S x.base).trans (Fintype.card_fin x.b)

abbrev point (i : x.I) : x.I := x.roster.get (i.cast x.length.symm)

theorem enumerate : (List.finRange x.b).map x.point = x.roster := by
  rw [← List.ofFn_eq_map]
  apply List.ext_get
  · rw [List.length_ofFn,x.length]
  intro i hi hj
  rw [List.get_ofFn]
  rfl

theorem enumerateMap {α : Type} (f : x.I → α) :
    List.ofFn (fun i => f (x.point i)) = x.roster.map f := by
  rw [List.ofFn_eq_map]
  exact List.map_map.symm.trans (congrArg (List.map f) x.enumerate)

abbrev indexed (i j : x.I) := x.cellLog (x.point i,x.point j)
abbrev encoded (i j : x.I) := vectorReply x.N (x.cells (x.point i) (x.point j)).data
abbrev array := (Payload.cosetCodec x.parent.n).option.list.list.put (Jobs.table x.attachment)

theorem indexed_log :
    ((List.finRange x.b).product (List.finRange x.b)).flatMap (fun p => x.indexed p.1 p.2) =
      x.script.flatMap x.cellLog := by
  erw [← Batch.row_order (List.finRange x.b) (List.finRange x.b) x.indexed]
  change _ = (x.roster ×ˢ x.roster).flatMap x.cellLog
  rw [← x.enumerate,← Batch.row_order _ _ (fun i j => x.cellLog (i,j))]
  simp only [List.flatMap_map]

theorem packed :
    Batch.packed (fun i => Batch.packed (x.encoded i)) = x.array := by
  let c := (Payload.cosetCodec x.parent.n).option
  let z := fun i j : x.I => (x.cells i j).data.map (GeneratorCoset.project (cover x.N))
  have hr (i : x.I) : Batch.packed (x.encoded i) =
      c.list.put (x.roster.map (z (x.point i))) := by
    have he := Batch.packed_codec c (fun j => z (x.point i) (x.point j))
    change _ = c.list.put (List.ofFn (fun j => z (x.point i) (x.point j))) at he
    erw [x.enumerateMap (z (x.point i))] at he
    exact he
  rw [funext hr]
  have he := Batch.packed_codec c.list (fun i => x.roster.map (z (x.point i)))
  change _ = c.list.list.put (List.ofFn (fun i => x.roster.map (z (x.point i)))) at he
  erw [x.enumerateMap (fun i => x.roster.map (z i))] at he
  exact he

end Scene

namespace Input

variable {α β : Type} {Γ : Formula.Context α} {x : α → Scene} (h : Input Γ x)

include h

theorem size : Num Γ (fun i => (x i).b) := by
  apply h.cuts.headField.congr
  intro i
  exact (field_zero _ _).trans List.length_ofFn

end Input

end GI.Quartic.Large.Linear.Jobs.VectorRAM.Split
