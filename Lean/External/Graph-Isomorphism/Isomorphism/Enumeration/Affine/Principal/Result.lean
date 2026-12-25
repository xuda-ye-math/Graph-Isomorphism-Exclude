module

public import Isomorphism.Quartic.Affine.Principal.Result
public import GIMachine.Enumeration.Affine.Advance.Cost
public import GIMachine.Enumeration.Affine.Principal.Capacity
public import GIReduce.Bound.Enumeration.Inflation.Scale
public import Isomorphism.Enumeration.Affine.Advance.Interface
public import Isomorphism.Enumeration.Affine.Principal.Attach
public import Isomorphism.Enumeration.Affine.Principal.Build
public import Isomorphism.Enumeration.Affine.Principal.Ending
public import Isomorphism.Enumeration.Affine.Principal.Traverse
public import Isomorphism.First.Enumeration.Projection.Inflation.Affine.Policy

@[expose] public section

/-!
# Controlled RAM realization of the principal reduction
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Principal

open Formula Image GI.Faithful GI.Vector.Affine
open Descent GI.RAM.Quartic.Aligned.Common GI.RAM.QuarticProjection.Inflation.Linear

variable {a i : ℕ} (H : ∀ d, GI.Simple.ExceptionalAut.{0} d a)

theorem Chain.enumerationTraverses (adv : EnumerationAdvances i H) (join : Assembles) : Chain.EnumerationTraverses H i := by
  obtain ⟨c,hc⟩ := advance_bound_enumeration i a
  obtain ⟨b,hb⟩ := packed_bound_enumeration i a
  exact Collect.enumerationTraverse H adv join (Collect.power c b)
    (fun z => Collect.tape_bound_enumeration z H (hc z) (hb z))

theorem Chain.enumerationBuilds (adv : EnumerationAdvances i H) (join : Assembles) : Chain.EnumerationBuilds H i :=
  Chain.enumerationBuild H (Chain.enumerationTraverses H adv join)

theorem Ending.enumerationRuns (T : Ending a i) (adv : EnumerationAdvances i H) (join : Assembles)
    (r : T.EnumerationRuns) : EnumerationLinearRoutine (T.solver H) :=
  T.enumerationAttach H (Chain.enumerationBuilds H adv join) r

end GI.RAM.First.Quartic.Inflation.Affine.Principal
