module

public import Isomorphism.Enumeration.Graph
public import GIReduce.Bound.Enumeration.Ordinary.Cells
public import GIReduce.Bound.Enumeration.Ordinary.Actions
public import GITheory.FPT.Classification
public import Isomorphism.First.Quartic.First.Linear.Jobs.Visible.Live
public import Isomorphism.Quartic.Model.Reduced.Remaining

@[expose] public section

/-!
# Uniform prices for the installed vector gate

Only the table allowance varies with the degree. The mixed width and the
orbit domain used to price a vector packet are unchanged. We can therefore
price the gate once using the original plan, and apply this price to every
installed invocation without fixing the degree.
-/

noncomputable section

variable {cellPower : ℕ} [GI.Enumeration.Cells cellPower]

namespace GI.Quartic.Model.Reduced.Installed

open GI.RAM GI.Quartic.OrdinaryRAM GI.Faithful.Ordinary
open GI.Faithful.Ordinary.Frame.Enumeration.Model (plan width seed)
open GI.Quartic.Model.Installed (localPlan)
open GI.Quartic.Large.Linear
open GI.Quartic.Large.Linear.Jobs.Visible

theorem vectorPower_eq (u v : Frame.Raised.Plan) (k l : ℕ) :
    vectorPower (plan u k) (width u k) = vectorPower (plan v l) (width v l) := by
  simp only [vectorPower, OrbitSolver.domain, plan, Frame.Enumeration.ready,
    Frame.Enumeration.Coverage.plan, Frame.Enumeration.Coverage.install, Frame.Enumeration.Coverage.prepare,
    Frame.Mixed.prepare, width, Frame.Enumeration.Coverage.width, seed]

/-- Choose both constants before the degree, the graph input, the
invocation and the code for the remaining cases. -/
theorem gate_price :
    ∃ A b : ℕ, ∀ d N : ℕ, 2 ≤ N → ∀ q : Jobs.Transport.Query,
      Jobs.Transport.Fits q
        (N ^ vectorPower (plan (localPlan base 0 0 d) 0) (width (localPlan base 0 0 d) 0)) →
      Jobs.Transport.gate.work q + 5 ≤ A * N^b := by
  obtain ⟨A,b,pay⟩ := uniform_price (plan base 0) (width base 0)
  refine ⟨A,b,?_⟩
  intro d N hn q h
  rw [vectorPower_eq _ base _ 0] at h
  exact pay N q hn h

section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

theorem gated_cases :
    ∃ A b : ℕ, ∀ (main : GI.CFSG.Factors)
      (code : Jobs.Kind → Block) (C r d : ℕ) (hd : 5 ≤ d)
      (a : Invocation (installedAt main d hd)) (N : ℕ), a.credit ≤ N →
      ActiveCases a GI.Enumeration.Table.reserve code (C * N^r) →
      Cases a.I a.P a.f GI.Enumeration.Table.reserve (guarded GI.Enumeration.Table.reserve code) a.reached
        ((C+A) * N ^ max r b) := by
  obtain ⟨A,b,pay⟩ := gate_price
  refine ⟨A,b,?_⟩
  intro main code C r d hd a N hn h
  have large : 0 < N := (by decide : 0 < 2).trans_le (a.two hn)
  have run := with_gate a GI.Enumeration.Table.reserve code hn (charge := A * N^b)
    (pay d N (a.two hn)) h
  have le : C * N^r + A * N^b ≤ (C+A) * N^(max r b) := by
    rw [Nat.add_mul]
    exact Nat.add_le_add (Nat.mul_le_mul_left C (Nat.pow_le_pow_right large (le_max_left _ _)))
      (Nat.mul_le_mul_left A (Nat.pow_le_pow_right large (le_max_right _ _)))
  exact ⟨fun L i x y path hr => (run.compare L i x y path hr).mono le,
    fun L i path hr => (run.probe L i path hr).mono le,
    fun L z y hy path hr => (run.preliminary L z y hy path hr).mono le,
    fun z hr => (run.orbit z hr).mono le,fun z hr => (run.vector z hr).mono le,
    fun z hr => (run.attachment z hr).mono le⟩

variable (main : GI.CFSG.Factors) (B : Routines)

/-- Dispatch the vanishing comparisons locally. The ordinary controller
retains its own code and budgets, so its row and active proofs can be used
without transferring the visit relation to a different invocation. -/
theorem remaining_of_live
    (rows : ∀ d (hd : 5 ≤ d) (a : Invocation (installedAt main d hd)) (N : ℕ),
      a.credit ≤ N → ∀ y, a.visited y →
        (a.site y).VisibleComparisons GI.Enumeration.Table.reserve (controller main B) N)
    (active : ∀ d (hd : 5 ≤ d) (a : Invocation (installedAt main d hd)) (N : ℕ),
      a.credit ≤ N → ∀ y, a.visited y →
        (a.site y).VisibleEquations GI.Enumeration.Table.reserve (controller main B) N)
    (extra : ∀ d (hd : 5 ≤ d) (a : Invocation (installedAt main d hd)) (N : ℕ),
      a.credit ≤ N → ActiveCases a GI.Enumeration.Table.reserve B.extra (B.coefficient * N^B.exponent)) :
    ∃ C : Routines, Remaining main C := by
  obtain ⟨A,b,paid⟩ := gated_cases
  let C : Routines := {B with
    extra := guarded GI.Enumeration.Table.reserve B.extra
    coefficient := B.coefficient + A
    exponent := max B.exponent b}
  refine ⟨C,rows,active,?_⟩
  intro d hd a N hn
  exact paid main B.extra B.coefficient B.exponent d hd a N hn (extra d hd a N hn)

end

open scoped GI.Quartic.OrdinaryRAM.DirectTiming

variable (main : GI.CFSG.Factors) (B : Routines)

/-- The only auxiliary jobs that still require a routine are the live
ones. The two ordinary assumptions here are the unmodified installed
comparison and active-equation specifications. -/
theorem enumeration_of_live
    (rows : ∀ d (hd : 5 ≤ d) (a : Invocation (installedAt main d hd)) (N : ℕ),
      a.credit ≤ N → ∀ y, a.visited y →
        (a.site y).VisibleComparisons GI.Enumeration.Table.reserve (controller main B) N)
    (active : ∀ d (hd : 5 ≤ d) (a : Invocation (installedAt main d hd)) (N : ℕ),
      a.credit ≤ N → ∀ y, a.visited y →
        (a.site y).VisibleEquations GI.Enumeration.Table.reserve (controller main B) N)
    (extra : ∀ d (hd : 5 ≤ d) (a : Invocation (installedAt main d hd)) (N : ℕ),
      a.credit ≤ N → ActiveCases a GI.Enumeration.Table.reserve B.extra (B.coefficient * N^B.exponent)) :
    UniformEnumerationGI := by
  obtain ⟨C,h⟩ := remaining_of_live main B rows active extra
  exact enumeration_of_remaining main C h

end GI.Quartic.Model.Reduced.Installed
