module

public import Isomorphism.First.Quartic.Ordinary.RowLayer.Instance
public import Isomorphism.First.Quartic.Ordinary.RowLayer.Images

@[expose] public section

/-!
# Row count, top permutation and owner from a visible frame

Lift each given top element along the restricted top map. The lift acts
on the numbered positions. Its descended permutation on kernel orbits is
the prescribed top action, independently of the particular lift.
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

namespace GI.Quartic.OrdinaryRAM.Regular.Rows

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.Faithful GI.Faithful.Ordinary

theorem parent_equiv {d : ℕ} {j : Internal d} {F : Frame j} (x : F.RowSource) (b : Bool)
    (q : x.Q) (k : Fin (F.positionCount b)) :
    (x.layer b).layer.parent (F.numberedPositions b (x.pick q).val k) =
      (x.projection b).rows q ((x.layer b).layer.parent k) := by
  obtain ⟨a,rfl⟩ := (F.positionNumber b).surjective k
  have he := x.row_apply b (x.pick q) a
  rw [x.pick_top] at he
  rw [F.numberedPositions_apply]
  exact he.symm

theorem visible_layers (o : First.Quartic.Inflation.Affine.Height.Operations) : LayerOps where
  rowCount h t _ hp := (h.system t hp o).classes
  row {_ _ b x} h t hw hp q hq := by
    have hk := (visible_marks o).position h t hw hp (fun i => (x i).source.pick (q i))
      (h.pick t q hq)
    exact (h.system t hp o).descend
      (fun i => (x i).F.numberedPositions b ((x i).source.pick (q i)).val)
      (fun i => ((x i).source.projection b).rows (q i)) hk
      (fun i => parent_equiv (x i).source b (q i))
  owner {_ _ b x} h t hw hp y hy :=
    (h.system t hp o).parent
      (fun i => (x i).F.positionNumber b (((x i).F.markNumber b).symm (y i)).1)
      ((visible_marks o).markPosition h t hw hp y hy)

end GI.Quartic.OrdinaryRAM.Regular.Rows

