module

public import GIReduce.Bound.Enumeration.Ordinary.Actions
public import Isomorphism.First.Quartic.First.Linear.Jobs.ChartRAM.Center.Graph

@[expose] public section

/-!
# Two copies of the same owner vector

The doubled chart uses the original row order in both blocks, hence
the same slot count. Copy the owner vector twice and replace just
its length by the doubled degree.
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.LogSquared.CoreRAM.Clock machineTime]

namespace GI.Quartic.Large.Linear.Jobs.ChartRAM

open GI.RAM GI.RAM.First GI.RAM.Formula GI.RAM.First.Image GI.Faithful
open GI.Abelian.Preliminary GI.Service GI.Abelian.Heavy.Compute.Central

open GI.RAM.ShortRead.Pullback GI.Quartic.OrdinaryRAM.Regular.Layers

open GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.Tasks GI.Height GI.Quartic.Large.Linear.Engine
open GI.Faithful.Ordinary.Frame.Enumeration
open GI.Quartic.OrdinaryRAM

open GI.Abelian.Preliminary.Centers

open GI.RAM.First.Quartic.Inflation.Affine.Principal

namespace Twin

variable {α β : Type} {Γ : Context α} {t : α → Twin}

abbrev owner (t : Twin) := t.C.slotIndex ∘ t.L.owner

theorem owners (t : Twin) : List.ofFn (fun a => (t.owner a).val) =
    t.x.X.owners ++ t.x.X.owners := by
  rw [List.ofFn_add]
  congr 1
  · apply congrArg List.ofFn
    funext a
    change (t.x.C.slotIndex (Paired.owner t.x.C t.x.L (Fin.castAdd _ a))).val = _
    rw [← finSumFinEquiv_apply_left,Paired.owner_left,t.x.slot_index]
    rfl
  · apply congrArg List.ofFn
    funext a
    change (t.x.C.slotIndex (Paired.owner t.x.C t.x.L (Fin.natAdd _ a))).val = _
    rw [← finSumFinEquiv_apply_right,Paired.owner_right,t.x.slot_index]
    rfl

theorem key (t : Twin) : FrameTable.Promotion.key t.owner =
    Codec.nat.put t.x.C.slotCount ++ (Codec.nat.put (t.x.n + t.x.n) ++
      (t.x.X.owners.flatMap Codec.nat.put ++ t.x.X.owners.flatMap Codec.nat.put)) := by
  rw [Visible.key_eq]
  change Codec.nat.put t.x.C.slotCount ++ Codec.nat.list.put
    (List.ofFn (fun a => (t.owner a).val)) = _
  simp only [Codec.list,List.length_ofFn]
  rw [t.owners,List.flatMap_append]

namespace Input

variable (h : Input Γ t)
include h

theorem key : Word Γ (fun i => FrameTable.Promotion.key (t i).owner) := by
  have ho : Word Γ (fun i => (t i).x.X.owners.flatMap Codec.nat.put) :=
    (Labels.readNat (n := fun i => (t i).x.X.owners.length) h.chart.data.owners).2
  exact (h.chart.slots.put.append (h.degree.put.append (ho.append ho))).congr
    (fun i => (t i).key.symm)

end Input
end Twin
end GI.Quartic.Large.Linear.Jobs.ChartRAM
