module

public import Isomorphism.First.Quartic.Ordinary.Elementary.Principal.Padded

@[expose] public section

/-!
# The real first row and the padded second pass
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

namespace GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.Principal

open GI.RAM GI.RAM.Formula GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.Large.Linear GI.RAM.First.Quartic.Inflation
open scoped IsMulCommutative GI.Faithful.Layer.Slice

open GI.Faithful.Ordinary.Elementary GI.RAM.First GI.RAM.First.Image
open GI.Vector.Affine.Frame.Types GI.Abelian.Types

attribute [local instance] Task.typeDecidable Task.typeFintype


open Layers GI.RAM.Quartic.Aligned

namespace Source

variable (s : Source)

abbrev Row := s.Label → s.Answer

def rowPacket (r : s.Row) :=
  Common.fields (List.ofFn fun j => Jobs.vectorReply s.N (r (s.roster.get j)))

abbrev Pivot := s.Label × GeneratorCoset s.N.G

abbrev pick (r : s.Row) : Option s.Pivot := Sparse.pick r s.roster

end Source

namespace Origin

variable (z : Origin) (d : Delivery z.toSource)

abbrev firstRow : z.Row := z.cell d z.base
abbrev firstLog := z.roster.flatMap (z.script d z.base)

abbrev pad (b : z.Label) : z.Grid := Padded.frame z.base b none (z.cell d)
abbrev padScript (b : z.Label) := Padded.frame z.base b ([] : Script) (z.script d)
abbrev secondLog (b : z.Label) :=
  z.roster.flatMap fun i => z.roster.flatMap (z.padScript d b i)

abbrev headStage := firstMarked z.N z.gamma z.task.leaf.simple z.task.leaf.positive
  z.quotient z.chart z.v z.target

abbrev sparse := Sparse.scan z.roster z.base z.N.G
abbrev replyAt (p : z.Label × z.Label) := z.cell d p.1 p.2
abbrev scriptAt (p : z.Label × z.Label) := z.script d p.1 p.2

theorem headResult : d.result z.headStage = z.sparse.run (z.replyAt d) := by
  unfold Delivery.result headStage
  rw [first_run,collect_run]
  rfl

theorem headTrace :
    d.trace z.headStage = (z.sparse.requests (z.replyAt d)).flatMap (z.scriptAt d) := by
  unfold Delivery.trace headStage
  rw [first_trace,collect_trace,List.flatMap_map,List.flatMap_map]
  rfl

theorem first_batch :
    (Sparse.batch z.N.G (Sparse.first z.roster z.base)).run (z.replyAt d) z.base =
      z.firstRow d := by
  funext j
  exact Sparse.batch_get (z.replyAt d) _ _ _
    (Sparse.first_mem z.roster z.base (z.task.typeList_full z.x.F) j)

theorem second_batch (b : z.Label) :
    (Sparse.batch z.N.G (Sparse.rest z.roster z.base b)).run (z.replyAt d) =
      z.pad d b :=
  Padded.batch z.roster z.base b (z.cell d)
    (z.task.typeList_nodup z.x.F) (z.task.typeList_full z.x.F)

theorem head_fail (h : z.pick (z.firstRow d) = none) :
    d.trace z.headStage = z.firstLog d ∧ d.result z.headStage = none := by
  rw [z.headTrace,z.headResult,sparse,Sparse.scan,Query.requests_bind,Query.run_bind,
    Sparse.batch_requests,z.first_batch]
  unfold Source.pick at h
  rw [h,Query.requests,Query.run,List.append_nil,Sparse.first,List.flatMap_map]
  exact ⟨rfl,rfl⟩

abbrev finish (c : z.Pivot) :=
  Sparse.finish z.roster z.base c.1 c.2.rep (z.firstRow d) (z.pad d c.1)

theorem head_ok (c : z.Pivot) (h : z.pick (z.firstRow d) = some c) :
    d.trace z.headStage = z.firstLog d ++ z.secondLog d c.1 ∧
      d.result z.headStage = z.finish d c := by
  obtain ⟨b,v⟩ := c
  rw [z.headTrace,z.headResult,sparse,Sparse.scan,Query.requests_bind,Query.run_bind,
    Sparse.batch_requests,z.first_batch]
  unfold Source.pick at h
  rw [h,Query.requests_bind,Query.run_bind,Query.run,Query.requests,List.append_nil,
    Sparse.batch_requests,z.second_batch,List.flatMap_append,Sparse.first,List.flatMap_map]
  exact ⟨congrArg (z.firstLog d ++ ·)
    (Padded.erased z.roster z.base b (z.script d) (z.task.typeList_nodup z.x.F)).symm,rfl⟩

end Origin

end GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.Principal
