module

public import Isomorphism.First.Quartic.Projection.Inflation.Affine.LeafFlow
public import GIMachine.SingleExponential.Affine.Descent.Problem
public import GIReduce.Bound.SingleExponential.Inflation.Projection
public import GIReduce.Bound.SingleExponential.Inflation.Scale
public import Isomorphism.SingleExponential.Affine.Descent.Routine
public import Isomorphism.SingleExponential.Affine.Descent.Policy

@[expose] public section

/-!
# Executing the two branches of an affine leaf
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Descent

open Formula GI.FiniteAlgebra.Transport GI.Vector.Affine GI.RAM.Quartic.Aligned.Common
open GI.RAM.QuarticProjection.Inflation.Linear

variable {i : ℕ} (D : ∀ d, Procedures d i) (L : ∀ d, LinearSolver d i)

def SingleExponentialOtherBranch := Routine (fun z : NonprincipalCase i => z.d) (fun z => z.singleExponentialCap)
  (fun z => z.input) (fun z => z.toLeaf.result D)

variable {α : Type} (e : α → Leaf i) (k : ℕ)

theorem principal_flow_singleExponential (hl : LinearResult D L) (hp : SingleExponentialLinearRoutine L)
    (v : ∀ a, (e a).M.V) (hv : ∀ a, (e a).x.origin = some (v a)) :
    Flow k (fun a => (e a).d) (fun a => (e a).singleExponentialCap)
      (fun a => (e a).input) (fun a => (e a).result D) := by
  have start := request e (Restrict.input (fun a => (e a).input)) v hv
  have call := (hp (fun a => (e a).principal (v a)) (k+1)).framed (fun a => (e a).saved)
  have done := finish_linear L e v hv (Restrict.input
    (fun a => Driver.frame (e a).saved ++ (e a).encoded L (v a)))
  have stop := done.congr (g := fun a => (e a).result D) (fun a => (hl _ _ (hv a)).symm)
  exact (Flow.word start).seq (call.seq (Flow.word stop))

theorem simple_via_singleExponential (hl : LinearResult D L) (hp : SingleExponentialLinearRoutine L) (hn : SingleExponentialOtherBranch D) :
    SingleExponentialSimple D := by
  intro α e k
  have start := tag e (Restrict.input fun a => (e a).input)
  apply (Flow.word start).seq
  apply Flow.branch (fun a => (e a).present)
  · let z := fun a : {a // (e a).present = true} => e a.val
    exact principal_flow_singleExponential D L z k hl hp (fun a => (z a).x.origin.get a.property)
      (fun a => (Option.some_get a.property).symm)
  · let z := fun a : {a // (e a).present = false} => e a.val
    have hv (a) : (z a).x.origin = none := by
      have h : (z a).x.origin.isSome = false := a.property
      cases ht : (z a).x.origin with
      | none => rfl
      | some w => rw [ht] at h; contradiction
    exact hn (fun a => ⟨z a,(z a).x.origin_none (hv a)⟩) k

end GI.RAM.First.Quartic.Inflation.Affine.Descent
