module

public import Isomorphism.LogSquared.LightRAM.RowColors
public import Isomorphism.LogSquared.LightRAM.RowPayload
public import Isomorphism.LogSquared.LightRAM.Encode

@[expose] public section

/-! # Assemble the packet of the weighted child in its original frame -/

noncomputable section
set_option autoImplicit false
namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.LightRAM

open Formula First First.Image First.Quartic.Inflation
open First.Quartic.Inflation.Affine.Mixed
open GI.Position.Batches GI.Position.Batches.Mixed
open GI.RAM.Quartic GI.FiniteAlgebra Module MulOpposite
open GI.Position.Batches.Context.Corrections

attribute [local instance] Job.baseModule Job.baseTower

open GI.Position.Batches
attribute [local instance] Job.primeAlg Job.primeTower Job.rightTower

attribute [local instance] RowCut.subModule RowCut.subTower
attribute [local instance] RowCut.slotModule RowCut.slotTower
open GI.RAM.Auxiliary.SingleExponential
variable {aux : Solver} {α : Type} {Γ : Formula.Context α} {u : α → Win}


namespace Ready

variable (h : Ready aux Γ u) (hc : Choices) (q : ∀ i, (u i).b.taskType)
    (hq : Word Γ (fun i => (u i).b.taskWord (q i)))
    (ok : ∀ i, q i ∈ (u i).taskList)
include h

theorem images : Word Γ (fun i => ((u i).child (q i)).images) := by
  let m := fun i => (u i).b.k
  let a := h.surface.liftFin m
  have w := a.expand _ (a.axis (fun z => z.2) (Num.finIndex Γ m))
  have v := a.visible
  exact Wire.imagesWord (x := fun i => (u i).child (q i)) h.surface.k
    (v.data.toRoot v.field v.origin (fun z => (v.valid z).frame) _ w)

include hc hq ok

set_option maxHeartbeats 1800000 in
theorem coefficients : Word Γ (fun i => ((u i).child (q i)).coefficients) := by
  let m := fun i => ((u i).child (q i)).N.m
  let n := fun z : Σ i, Fin (m i) => (u z.1).b.k
  apply Wire.coefficientWord (x := fun i => (u i).child (q i)) h.surface.k
    (dimension h hc q hq ok)
  exact coeffAt (Γ := (Γ.bindFin m).bindFin n) (u := fun z => u z.1.1) ((h.liftFin m).liftFin n) hc
    (fun z => q z.1.1) ((hq.liftFin m).liftFin n) (fun z => ok z.1.1)
    (fun z => z.1.2) (fun z => z.2) ((Num.finIndex Γ m).liftFin n) (Num.finIndex _ n)

set_option maxHeartbeats 800000 in
theorem send : Word Γ (fun i => ((u i).child (q i)).packet) := by
  have e := h.surface.visible.child (fun i => (u i).b.i) h.surface.shown
  exact (packet_iff (x := fun i => (u i).child (q i))).mpr
    ⟨h.surface.visible.data.prime,h.surface.k,dimension h hc q hq ok,
      e.count,e.width,h.surface.actual,h.surface.ambient,e.marks,colors h q,
      source h hc q hq,aligned h hc q,coefficients h hc q hq ok,images h q⟩

end Ready

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.LightRAM
