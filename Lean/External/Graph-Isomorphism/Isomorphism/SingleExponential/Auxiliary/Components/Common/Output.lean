module

public import Isomorphism.SingleExponential.Auxiliary.Components.Common.Success
public import Isomorphism.SingleExponential.Auxiliary.Components.Side

@[expose] public section

/-!
# Returning the strict side in ambient coordinates

Push the simultaneous algebra through the original coefficient
inclusion. Canonical elimination gives the basis used by the
next restriction, in the unchanged ambient order.
-/

noncomputable section
set_option autoImplicit false

namespace GI.RAM.Auxiliary.SingleExponential.Components

open GI.Auxiliary.Residue GI.Auxiliary.SingleExponential.Components
open GI.Auxiliary.SingleExponential.Recursion GI.Position.Batches Module

open Formula First First.Image GI.Faithful GI.RAM.Quartic GI.FiniteAlgebra
open Double
open First.Quartic.Inflation BasisRAM

open Ideals Aggregate

variable {α β : Type} {Γ : Context α} {Δ : Context β} {p : α → ℕ}
    [∀ i, Fact (p i).Prime] {G X W : α → Type} [∀ i, Group (G i)]
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    [∀ i, Ring (W i)] [∀ i, Algebra (ZMod (p i)) (W i)]
variable {q : ∀ i, Comparison (p i) (G i) (X i) (W i)}

variable [∀ i, Finite (W i)] {d : Hand}
    {A : ∀ i, Demand (q i).P (q i).R (q i).x.val (q i).y.val d}

namespace Listed

variable (h : Listed Γ q d A)
include h

theorem commonBasis :
    Subbasis Γ (fun i => (q i).ambient.2)
      (fun i => (Common.algebra (A i).rules).toSubmodule) := by
  have m := h.joint.thenMap (h.known.toView.side d)
  refine image _ _ ?_ m
  intro i
  ext x
  constructor
  · rintro ⟨a,rfl⟩
    exact ⟨_,a.property,rfl⟩
  · rintro ⟨a,ha,rfl⟩
    exact ⟨⟨a,ha⟩,rfl⟩

omit h in
theorem right {A : ∀ i, Demand (q i).P (q i).R (q i).x.val (q i).y.val .right} (v : Listed Γ q .right A)
    (s : ∀ i, Common.Successful (A i).rules (q i).gens) :
    Shrunk Γ (fun i => (q i).ambient) (fun i => (q i).gens)
      (fun i => Demand.right (A := A i) ((s i).finish ((q i).sideBasis .right).2 (q i).top))
      (fun i => standardBasis (q i).ambient.2 (Common.algebra (A i).rules).toSubmodule) :=
  ⟨v.commonBasis,v.shift s,v.lifts s⟩

omit h in
theorem left {A : ∀ i, Demand (q i).P (q i).R (q i).x.val (q i).y.val .left} (v : Listed Γ q .left A)
    (s : ∀ i, Common.Successful (A i).rules (q i).gens) :
    Shrunk Γ (fun i => (q i).ambient) (fun i => (q i).gens)
      (fun i => Demand.left (A := A i) ((s i).finish ((q i).sideBasis .left).2 (q i).top))
      (fun i => standardBasis (q i).ambient.2 (Common.algebra (A i).rules).toSubmodule) :=
  ⟨v.commonBasis,v.shift s,v.lifts s⟩

end Listed

end GI.RAM.Auxiliary.SingleExponential.Components
