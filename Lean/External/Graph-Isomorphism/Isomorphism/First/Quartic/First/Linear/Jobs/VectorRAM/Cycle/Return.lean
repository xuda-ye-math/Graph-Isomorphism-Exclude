module

public import GIReduce.Bound.Enumeration.Ordinary.Cells
public import GIReduce.Bound.Enumeration.Ordinary.Actions
public import Isomorphism.First.Quartic.First.Linear.Jobs.VectorRAM.Cycle.Observe

@[expose] public section

/-!
# Writing the final state and tagged output

The second candidate is the reduced list from the residual socle.
If it splits, emit the matrix list. Otherwise the terminal output is
the original center list after reduction. In either case the state is
kept unchanged for the remaining rounds.
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.LogSquared.CoreRAM.Clock machineTime]

variable {cellPower : ℕ} [GI.Enumeration.Cells cellPower]

namespace GI.Quartic.Large.Linear.Jobs.VectorRAM

open GI.RAM GI.RAM.Formula GI.Quartic.OrdinaryRAM
open GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.Faithful.Ordinary.Frame.Enumeration GI.Tasks
open GI.Faithful.Ordinary.Elementary GI.Faithful.Ordinary.Elementary.LinearSolver
open scoped IsMulCommutative GI.Faithful.Layer.Slice

attribute [local instance] Task.typeDecidable Task.typeFintype

variable {d e k N : ℕ} {hd : 5 ≤ d} {t : Raised.Plan} {U : Installation t e hd k}
    {j : Internal d} {R : Frame j}

open GI.Vector.Homogeneous (Relative)

namespace Core

open GI.RAM.First GI.RAM.First.Image
open GI.Vector.Homogeneous

variable {α β : Type} {Γ : Context α} {x : α → Jobs.Transport.Query}

open GI.Vector.Homogeneous.Relative
open GI.Quartic.Large.Linear.Jobs.Transport (Query)

namespace Cycle

open GI.Quartic

variable {q : Jobs.Transport.Query}

variable (input : Ready Γ x) (s : ∀ i, State (x i)) (known : Recorded Γ x s)
    (h : ∀ i, (s i).OneType) (empty : ∀ i, (first (s i)).scan = none)
    (he : ∀ i, done (s i) (h i))
    (hw : Word Γ (fun i => listWord (x i) (remaining (s i) (h i) (he i))))

include input hw

theorem second_list : Word Γ (fun i => listWord (x i) (second (s i) (h i) (he i)).gens) :=
  Atom.Probe.short (fun i => Initial.view (x i))
    (fun i => remaining (s i) (h i) (he i)) input.data.degree hw

include empty known

theorem stopping : Observed Γ x s := by
  let c := fun i => second (s i) (h i) (he i)
  have hc := second_list input s h he hw
  apply frozen known (fun i => prepared (s i) (h i) (he i))
    (fun i => finish (s i) (empty i) (h i) (he i))
  let P := fun i => (c i).scan = none
  apply cases_word (P := P) (Cuts.empty input c hc)
  · let f := @Subtype.val α P
    have w := (Num.const Γ 0).put.append (first_list input s known)
    exact (w.reindex f).congr fun i =>
      (lifts_eq (s (f i)) (h (f i)) (he (f i)) (empty (f i)) i.property).symm
  · let f := @Subtype.val α (fun i => ¬P i)
    choose r hr using fun i : {i // ¬P i} => found (c := c (f i)) i.property
    have w := Cuts.output (input.reindex f) (fun i => c (f i)) (hc.reindex f) r hr
    exact w.congr fun i => congrArg (code (x (f i)))
      (split_eq (s (f i)) (h (f i)) (he (f i)) (empty (f i)) (r i) (hr i)).symm

end Cycle

end Core

end GI.Quartic.Large.Linear.Jobs.VectorRAM

