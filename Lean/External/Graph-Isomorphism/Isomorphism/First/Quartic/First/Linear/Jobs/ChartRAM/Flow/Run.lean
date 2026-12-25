module

public import GIReduce.Bound.Enumeration.Ordinary.Actions
public import Isomorphism.First.Quartic.First.Linear.Jobs.ChartRAM.Flow.After

@[expose] public section

/-!
# Playing the full chart dialogue

The computed selection bit decides between a single ordinary
comparison and the three-stage dialogue. In both cases the returned
coset is compressed once more by the common caller.
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

namespace GI.Quartic.Large.Linear.Jobs.ChartRAM

open GI.RAM GI.RAM.First GI.RAM.Formula GI.RAM.First.Image GI.Faithful
open GI.Abelian.Preliminary GI.Service GI.Abelian.Heavy.Compute.Central

open GI.RAM.ShortRead.Pullback GI.Quartic.OrdinaryRAM.Regular.Layers

open GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.Tasks GI.Height GI.Quartic.Large.Linear.Engine
open GI.Faithful.Ordinary.Frame.Enumeration
open GI.Quartic.OrdinaryRAM

open GI.Quartic.OrdinaryRAM.Regular

namespace Site

variable (y : Site)

abbrev large : y.Program := y.x.linked.dialogue y.x.left y.x.right
abbrev small : y.Program := y.x.r.conversion

theorem selected (hs : y.x.C.selected = true) : y.transcript = y.large :=
  ite_eq_left hs

theorem unselected (hs : ¬ y.x.C.selected = true) : y.transcript = y.small :=
  ite_eq_right hs

end Site

namespace Running

variable {α β : Type} {Γ : Context α} {y : α → Site} {r : Tables.Rates}
    {T : ∀ d, 5 ≤ d → Tables.Reduction r d} (h : Running Γ y T)
include h

variable (s : ∀ i, (y i).Schedule)

theorem large (hs : ∀ i, (y i).x.C.selected = true) :
    Plays Γ (fun i => (s i).log (y i).large) (fun i => (y i).output (y i).large) := by
  let r := fun i => (y i).value (.matching (y i).first)
  let p := fun i => (y i).x.linked.next (y i).x.left ((y i).x.candidate (r i))
  apply Plays.bind (h.matching s hs) (r := fun i => (s i).log (p i))
  intro β e recv
  exact (h.reindex e).afterMatching (fun i => s (e i)) (fun i => hs (e i))
    (fun i => r (e i)) recv

theorem small :
    Plays Γ (fun i => (s i).log (y i).small) (fun i => (y i).output (y i).small) :=
  (h.ordinary s (fun i => (y i).x.simple) h.given.left h.given.right).congr
    (fun _ => (List.append_nil _).symm) (fun _ => rfl)

theorem play : Plays Γ (fun i => (s i).script)
    (fun i => (y i).output (y i).transcript) := by
  apply Plays.ifTest h.given.selected
  · intro β e hs
    exact ((h.reindex e).large (fun i => s (e i)) hs).congr
      (fun i => congrArg (s (e i)).log ((y (e i)).selected (hs i)).symm)
      (fun i => congrArg (y (e i)).output ((y (e i)).selected (hs i)).symm)
  intro β e hs
  exact ((h.reindex e).small (fun i => s (e i))).congr
    (fun i => congrArg (s (e i)).log ((y (e i)).unselected (hs i)).symm)
    (fun i => congrArg (y (e i)).output ((y (e i)).unselected (hs i)).symm)

theorem run : Plays Γ (fun i => (s i).script) (fun i => (y i).response) := by
  apply Plays.finish (h.play s)
  intro β e recv
  exact (h.given.reindex e).packed (fun i => (y (e i)).raw (y (e i)).transcript) recv

end Running
end GI.Quartic.Large.Linear.Jobs.ChartRAM
