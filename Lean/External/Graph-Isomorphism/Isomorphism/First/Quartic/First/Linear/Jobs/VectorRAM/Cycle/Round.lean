module

public import GIReduce.Bound.Enumeration.Ordinary.Cells
public import GIReduce.Bound.Enumeration.Ordinary.Actions
public import Isomorphism.First.Quartic.First.Linear.Jobs.VectorRAM.Cycle.Return
public import Isomorphism.First.Quartic.First.Linear.Jobs.VectorRAM.Core.Visible.Residual
public import Isomorphism.First.Quartic.First.Linear.Jobs.VectorRAM.Core.Result

@[expose] public section

/-!
# The complete cyclic-core algorithm on the given bit packet

Two finite branches select the current round. All three intermediate
generator lists come from their actual algorithms on the numbered
permutation cover. The loop executes a fixed number of these rounds
and emits the exact result of the semantic core search.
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

include input known h

theorem residual (he : ∀ i, done (s i) (h i)) :
    Word Γ (fun i => listWord (x i) (remaining (s i) (h i) (he i))) := by
  let D := fun i => innerCenter (s i).E
  have : ∀ i, (D i).Normal := fun i =>
    Subgroup.Normal.of_map_subtype (s i).stage.center_normal
  exact input.residualRows D (fun i => (s i).E) (fun i => (s i).stop (rad (s i) (h i)) (he i))
    (fun i => (s i).base.gens) (fun i => (s i).base.generated)
    (fun i => ((s i).central (h i)).gens) (fun i => ((s i).central (h i)).generated)
    known.base (input.central s known h)

include empty in
theorem remaining_case : Observed Γ x s := by
  let P := fun i => done (s i) (h i)
  apply Cycle.branch (P := P) (check input s known h)
  · let f := @Subtype.val α P
    exact stopping (input.reindex f) (fun i => s (f i)) (known.reindex f)
      (fun i => h (f i)) (fun i => empty (f i)) (fun i => i.property)
      (residual (input.reindex f) (fun i => s (f i)) (known.reindex f)
        (fun i => h (f i)) (fun i => i.property))
  · let f := @Subtype.val α (fun i => ¬P i)
    exact continuing (input.reindex f) (fun i => s (f i)) (known.reindex f)
      (fun i => h (f i)) (fun i => empty (f i)) (fun i => i.property)

end Cycle

open GI.Quartic.Large.Linear.Jobs.VectorRAM.Core.Cycle

theorem round : Round := by
  intro α Γ x input s known
  let P := fun i => (first (s i)).scan = none
  apply Cycle.branch (P := P) (Cuts.empty input (fun i => first (s i)) (first_list input s known))
  · let f := @Subtype.val α P
    exact remaining_case (input.reindex f) (fun i => s (f i)) (known.reindex f)
      (fun i => one (s (f i)) i.property) (fun i => i.property)
  · let f := @Subtype.val α (fun i => ¬P i)
    exact immediate_case (input.reindex f) (fun i => s (f i)) (known.reindex f)
      (fun i => i.property)

theorem program : Program := of_round round

end Core

end GI.Quartic.Large.Linear.Jobs.VectorRAM

