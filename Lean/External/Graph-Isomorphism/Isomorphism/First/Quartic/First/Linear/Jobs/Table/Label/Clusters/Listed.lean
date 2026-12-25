module

public import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Label.Clusters.Cutoff
public import GIMachine.First.Quartic.TerminalLifts.Select

@[expose] public section

/-!
# The listed branch

The selected rows are read directly from the scan result followed
by the alignment packet. Each trial imposes its list on the same
scope. The ordered gather then merges and compresses the replies.
-/

noncomputable section

namespace GI.Quartic.TableRAM.Primitive.Labelled.Clusters

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open GI.RAM.First.Quartic
open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.RAM.First.Labels
open GI.Faithful GI.Tables GI.Tables.Label GI.Tables.Fixed
open Interpreter (Access Leaf)
open Subsets (Place Permit RunsAt)

namespace Fibre

variable (x : Fibre)

abbrev symbols := First.Listed.source x.z.p.base x.z.p.P x.a x.z.padded x.u x.lifts

abbrev selected (i : Fin x.lifts.length) :=
  x.z.p.P.selected x.a x.z.padded x.u (x.lifts.get i)

abbrev impose (i : Fin x.lifts.length) := Subsets.Scoped.impose x.D (x.selected i)

abbrev listed := x.D.collect x.impose

theorem selection (i : Fin x.lifts.length) :
    TerminalLifts.selection x.symbols i.val = First.Listed.Merge.stream x.D.base (x.selected i) :=
  TerminalLifts.selection_eq x.z.p.base x.z.p.P x.a x.z.padded x.u x.lifts i

theorem listed_eq (h : x.long) (e : x.limited) :
    x.task = Query.charge
      (x.z.point.scanUnits x.z.p.S x.a * x.D.x.t.measure x.D.x.R ^ x.D.x.r.operation)
      x.listed := by
  unfold task Point.localMatch
  split
  · exact False.elim (h.not_ge ‹_›)
  split
  · rfl
  exact False.elim (‹¬ _› e)

end Fibre

variable {α : Type} {Γ : Context α} {x : α → Fibre}

theorem Enabled.listed (k : Enabled Γ x) (h : ∀ i, (x i).long)
    (e : ∀ i, (x i).limited) (port : Permit Γ (fun i => (x i).D) (fun i => (x i).task)) :
    RunsAt Γ (fun i => (x i).D) (fun i => (x i).task) := by
  have live : Permit Γ (fun i => (x i).D) (fun i => (x i).listed) := by
    apply port.restrict
    intro i q hq
    change q ∈ ((x i).task.requests _)
    rw [(x i).listed_eq (h i) (e i)]
    exact hq
  have cols := k.lifted h e
  have n : Num Γ (fun i => (x i).lifts.length) :=
    cols.count.congr (fun i => List.length_map _)
  have symbols : Word Γ (fun i => (x i).symbols) := Word.append cols k.raw
  have run : RunsAt Γ (fun i => (x i).D) (fun i => (x i).listed) := by
    apply k.toGiven.scope.gather n (fun i => (x i).impose) live
    intro β Δ f inc j hj allowed
    have data := k.toGiven.scope.weaken inc
    apply data.impose (fun i => (x (f i)).selected (j i)) allowed
    exact (TerminalLifts.selection_word (symbols.pull f inc.port inc.value) hj).congr
      (fun i => (x (f i)).selection (j i))
  apply run.congr
  · intro i
    dsimp only
    rw [(x i).listed_eq (h i) (e i)]
    rfl
  intro i
  dsimp only
  rw [(x i).listed_eq (h i) (e i)]
  rfl

end GI.Quartic.TableRAM.Primitive.Labelled.Clusters

