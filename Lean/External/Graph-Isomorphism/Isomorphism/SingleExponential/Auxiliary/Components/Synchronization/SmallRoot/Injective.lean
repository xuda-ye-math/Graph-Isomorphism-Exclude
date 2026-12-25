module

public import GITheory.Auxiliary.SingleExponential.Components.Synchronization.Entry
public import Isomorphism.SingleExponential.Auxiliary.Components.Engine.Choice

@[expose] public section

/-!
# Returning a comparison with separate centers

An injective center map leaves only one independent condition at
each center. The existing success path can consume the witnesses
at the identity and at each displayed generator directly.
-/

noncomputable section
set_option autoImplicit false

namespace GI.RAM.Auxiliary.SingleExponential.Components.Part

open GI.Auxiliary.SingleExponential.Components
open GI.Auxiliary.SingleExponential.Components.Synchronization
open Double Ideals Aggregate
open scoped GI.RAM.Auxiliary.SingleExponential.Double.Job

theorem injectiveSuccess {w : Site} (a : Part w) {r : Hand} (b : a.q.DemandAt r)
    (inj : Function.Injective b.c) : Common.Successful b.rules a.q.gens :=
  ⟨injective_exists_target b.rules inj,fun j => injective_exists_source b.rules inj (a.q.gens.get j)⟩

end GI.RAM.Auxiliary.SingleExponential.Components.Part
