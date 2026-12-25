module

public import Isomorphism.First.Quartic.Ordinary.Layers.Scene
public import Isomorphism.First.Quartic.Ordinary.ChildTop.Result
public import Isomorphism.First.Quartic.Ordinary.LayerFrame.Paired
public import Isomorphism.First.Quartic.Ordinary.LayerFrame.Slices
public import Isomorphism.First.Quartic.Ordinary.LayerPair.Correlation
public import Isomorphism.First.Quartic.Ordinary.LayerPair.Output

@[expose] public section

/-!
# Constructing the visible operations

The slot map clips the lift of each kernel permutation. The top
action has its own field and is transported to the new generator
list whenever the cover is recompressed.
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

namespace GI.Quartic.OrdinaryRAM.Regular.Layers

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame

def eligible (x : Input) : Prop := 0 < x.F.m ∧ FrameTable.Pointwise x.F

theorem eligible_both (x : Input) (hm : 0 < x.F.taskMass) (hp : FrameTable.Pointwise x.F) :
    Ready eligible x := by
  obtain ⟨i,_⟩ := x.F.has_part.mp hm
  have hn : 0 < x.j.degree := by
    have h := hm.trans_le x.F.taskMass_degree
    by_contra! he
    rw [Nat.eq_zero_of_le_zero he] at h
    omega
  exact ⟨⟨Nat.zero_lt_of_lt i.isLt,hp⟩,fun z =>
    ⟨Visible.original_pos hn z,Visible.original_pointwise hp z⟩⟩

variable (o : First.Quartic.Inflation.Affine.Height.Operations)

include o

set_option maxHeartbeats 1200000 in
theorem operations : Operations eligible where
  empty hx h b :=
    bit_isZero (Visible.positions hx (fun i => (h i).1) (fun i => (h i).2) o b)
  correlation hx h b :=
    Pair.correlation hx b (Visible.slice hx (fun i => (h i).1) (fun i => (h i).2) o b)
  skip hx h := Pair.skipPairs hx (fun i => (h i).1)
  pack hx h b w z hw hz :=
    Pair.pack hx (fun i => (h i).1) b
      (Visible.slice hx (fun i => (h i).1) (fun i => (h i).2) o b) w hw z hz
  output hx h b w z hw hz :=
    Pair.output hx (fun i => (h i).1) b
      (Visible.slice hx (fun i => (h i).1) (fun i => (h i).2) o b) w hw z hz

set_option maxHeartbeats 1200000 in
theorem access : Access eligible where
  ops := operations o
  lower s h := Visible.partSlice s.data (fun i => (h i).1) (fun i => (h i).2) o (some false)
  leftover s h := Visible.leftover s.data (fun i => (h i).1) (fun i => (h i).2) o
  direct s h :=
    ChildTop.write (ChildTop.direct s.data s.top)
      (Visible.direct s.data (fun i => (h i).1) (fun i => (h i).2)
        (Visible.witnessSlice s.data (fun i => (h i).1) (fun i => (h i).2) o))
  paired s h z hz :=
    ChildTop.write (ChildTop.paired s.data s.top (fun i => (h i).1) z)
      (Visible.paired s.data (fun i => (h i).1) (fun i => (h i).2)
        (Visible.witnessSlice s.data (fun i => (h i).1) (fun i => (h i).2) o) z hz)
  double s h z hz :=
    ⟨Visible.doubled s.data (fun i => (h i).1) (fun i => (h i).2) z hz,
     ChildTop.original s.data s.top (fun i => (h i).1) z,s.scale,s.work⟩

end GI.Quartic.OrdinaryRAM.Regular.Layers
