module

public import GIReduce.Bound.Enumeration.Ordinary.Cells
public import GIReduce.Bound.Enumeration.Ordinary.Actions
public import Isomorphism.First.Quartic.First.Linear.Jobs.VectorRAM.Cycle.Steps

@[expose] public section

/-!
# Decoding the stopping branch

The local test first revisits the center. It has the same ordered
generators as at entry to this round, so its scan is still empty.
The residual test either supplies a split or returns the reduced
central generators as the required lifts.
-/

noncomputable section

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

variable (s : State q) (h : s.OneType) (he : done s h)

abbrev remaining :=
  let _ : (innerCenter s.E).Normal := Subgroup.Normal.of_map_subtype s.stage.center_normal
  q.A.residualRows (s.stop (rad s h) he) s.base.gens s.base.generated
    (s.central h).gens (s.central h).generated

abbrev second :=
  let _ : (innerCenter s.E).Normal := Subgroup.Normal.of_map_subtype s.stage.center_normal
  q.A.candidateOf (residualTest (innerCenter s.E) s.E) (s.stop (rad s h) he).test_normal
    (remaining s h he)
    (q.A.residualRows_eq (s.stop (rad s h) he) s.base.gens s.base.generated
      (s.central h).gens (s.central h).generated)

theorem split_eq (e : (first s).scan = none) (r : q.A.Restriction)
    (er : (second s h he).scan = some r) :
    prepared s h he = .inr r := by
  dsimp only [prepared,prepareCore,coreTest]
  split
  · rename_i t ht
    exact (Option.some_ne_none _ (ht.symm.trans e)).elim
  · split
    · rename_i t ht
      exact congrArg Sum.inr (Option.some.inj (ht.symm.trans er))
    · rename_i ht
      exact (Option.some_ne_none _ (er.symm.trans ht)).elim

theorem lifts_eq (e : (first s).scan = none) (er : (second s h he).scan = none) :
    code q (prepared s h he) = Codec.nat.put 0 ++ listWord q (first s).gens := by
  dsimp only [prepared,prepareCore,coreTest]
  split
  · rename_i t ht
    exact (Option.some_ne_none _ (ht.symm.trans e)).elim
  · split
    · rename_i t ht
      exact (Option.some_ne_none _ (ht.symm.trans er)).elim
    · rfl

end Cycle

end Core

end GI.Quartic.Large.Linear.Jobs.VectorRAM

