module

public import Isomorphism.First.Enumeration.Table.Computes
public import GIReduce.Bound.Enumeration.Ordinary.Actions
public import Isomorphism.First.Quartic.First.Linear.Jobs.AttachRAM.Scene

@[expose] public section

/-!
# The projected table of the attachment

The prefix has no child visits. Its ordinary questions retain their
original order and are charged through the outer table routine. The
final compression is performed even on a short answer.
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

namespace GI.Quartic.Large.Linear.Jobs.AttachRAM

open GI.RAM GI.RAM.Formula GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.Faithful.Ordinary.Frame.Enumeration GI.Tasks
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular
open GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open scoped IsMulCommutative GI.Faithful.Layer.Slice

namespace Scene

variable (x : Scene)

abbrev prefixLabels : List x.Label := (x.projection.requests x.f).map Sum.inr
abbrev firstLog := x.prefixLabels.map x.message

abbrev compressed := Tables.shrink x.a.projectedTop (x.front.outer.run x.front.f)

abbrev firstWord := Pullback.reply x.a.projectedTop.action x.projected

theorem first_log : x.front.log = x.firstLog := by
  unfold firstLog prefixLabels projection GI.Faithful.Ordinary.Frame.Enumeration.FullAttachment.projectedProgram
  rw [Query.requests,Query.requests_bind,Query.requests,List.append_nil,List.map_map]
  rfl

theorem first_result : x.compressed = x.projected := by
  unfold projected projection GI.Faithful.Ordinary.Frame.Enumeration.FullAttachment.projectedProgram
  rw [Query.run,Query.run_bind,Query.run]
  rfl

theorem first_good : x.a.projectedGood x.projected :=
  x.a.projected_correct x.S x.budget x.gate x.f (fun z _ => x.valid z)

theorem prefix_visits : x.prefixLabels.filterMap Sum.getLeft? = [] := by
  simp [prefixLabels,Function.comp_def]

theorem prefix_queries :
    x.prefixLabels.flatMap (Wire.requests x.P x.f x.node) = x.projection.requests x.f := by
  rw [prefixLabels,List.flatMap_map]
  simp [Wire.requests]

end Scene

namespace Given

variable {α : Type} {Γ : Formula.Context α} {x : α → Scene} (h : Given Γ x)

include h

theorem reindex {β : Type} (e : β → α) :
    Given (Γ.reindex e) (fun i => x (e i)) :=
  ⟨h.degree.reindex e,h.scale.reindex e,h.data.pull e id (fun _ _ => rfl)⟩

variable {ρ : Tables.Rates} {T : ∀ d, 5 ≤ d → Tables.Reduction ρ d}
    (good : TableRAM.EnumerationComputes T GI.Quartic.OrdinaryRAM.Timing.work) (rate : ∀ i, (x i).q.t.rates = ρ)
    (actual : ∀ i, HEq (x i).S.tables (T (x i).q.d (x i).hd))

include good rate actual

theorem raw : Layers.Plays Γ (fun i => (x i).front.log) (fun i => (x i).front.answer) := by
  have hh : Word Γ (fun i => (x i).front.header) :=
    (Word.bit Γ false).append h.data.parent.measure.put
  have hp := h.data.packet (fun i => (x i).gate)
  exact good.direct (fun i => (x i).front) (fun i => (x i).hd) rate actual
    h.degree h.scale hp (fun i z _ => (x i).valid z) hh (fun _ => rfl)

theorem first : Layers.Plays Γ (fun i => (x i).firstLog) (fun i => (x i).firstWord) := by
  have run : Layers.Plays Γ (fun i => (x i).front.log)
      (fun i => Pullback.reply (x i).a.projectedTop.action (x i).compressed) := by
    apply (h.raw good rate actual).finish
    intro β e answers
    exact TableRAM.shrinkWord (fun i => (x (e i)).a.projectedTop)
      (fun i => (x (e i)).front.outer.run (x (e i)).front.f)
      (h.data.jointDegree.reindex e) answers
  exact run.congr (fun i => (x i).first_log) (fun i =>
    congrArg (Pullback.reply (x i).a.projectedTop.action) (x i).first_result)

end Given

end GI.Quartic.Large.Linear.Jobs.AttachRAM
