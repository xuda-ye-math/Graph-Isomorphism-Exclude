module

public import Isomorphism.First.Quartic.Projection.Inflation.Affine.Inputs
public import Isomorphism.First.Quartic.Projection.Inflation.Affine.Policy
public import GIMachine.Quartic.Affine.Nonprincipal.View

@[expose] public section

/-!
# Executing the two branches of an affine leaf

The origin determines which solver runs. For linear transport the
program frames the permutation degree, calls the solver and shortens
the returned generators on the original ordered points. A nonlinear
call returns its own shortened reply.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Descent

open Formula GI.FiniteAlgebra.Transport GI.Vector.Affine GI.RAM.Quartic.Aligned.Common
open GI.RAM.QuarticProjection.Inflation.Linear

variable {i : ℕ} (D : ∀ d, Procedures d i) (L : ∀ d, LinearSolver d i)

namespace Leaf

variable (z : Leaf i) (v : z.M.V)

def linear := (L z.d).run z.M z.h z.hn z.hs v (z.x.target + v)

def encoded := Solvable.reply z.u (z.linear L v).answer

theorem solutions (hv : z.x.origin = some v) :
    answers (z.linear L v).answer = z.x.solutions :=
  (z.linear L v).exact.trans (z.x.linear_fiber hv).symm

def shortened (hv : z.x.origin = some v) :=
  Solvable.reply z.u (z.x.finish (z.linear L v).answer (z.solutions L v hv)).answer

end Leaf

def LinearResult := ∀ (z : Leaf i) (v : z.M.V) (hv : z.x.origin = some v),
  z.result D = z.shortened L v hv

def OtherBranch := Routine (fun z : NonprincipalCase i => z.d) (fun z => z.cap)
  (fun z => z.input) (fun z => z.toLeaf.result D)

variable {α : Type} (e : α → Leaf i) (k : ℕ)

theorem finish_linear {Γ : Context α} (v : ∀ a, (e a).M.V)
    (hv : ∀ a, (e a).x.origin = some (v a))
    (h : Word Γ (fun a => Driver.frame (e a).saved ++ (e a).encoded L (v a))) :
    Word Γ (fun a => (e a).shortened L (v a) (hv a)) := by
  obtain ⟨hm,hr⟩ := Fields.split h
  have hn : Num Γ (fun a => (e a).m) := hm.headField.congr fun a =>
    by simpa only [Leaf.saved,List.append_nil] using field_zero (e a).m []
  exact Nonprincipal.finish (fun a => (e a).view) (fun a => (e a).x)
    (fun a => ((e a).linear L (v a)).answer)
    (fun a => (e a).solutions L (v a) (hv a)) hn hr

theorem principal_flow (hl : LinearResult D L) (hp : LinearRoutine L)
    (v : ∀ a, (e a).M.V) (hv : ∀ a, (e a).x.origin = some (v a)) :
    Flow k (fun a => (e a).d) (fun a => (e a).cap)
      (fun a => (e a).input) (fun a => (e a).result D) := by
  have start := request e (Restrict.input (fun a => (e a).input)) v hv
  have call := (hp (fun a => (e a).principal (v a)) (k+1)).framed (fun a => (e a).saved)
  have done := finish_linear L e v hv (Restrict.input
    (fun a => Driver.frame (e a).saved ++ (e a).encoded L (v a)))
  have stop := done.congr (g := fun a => (e a).result D) (fun a => (hl _ _ (hv a)).symm)
  exact (Flow.word start).seq (call.seq (Flow.word stop))

theorem simple_via (hl : LinearResult D L) (hp : LinearRoutine L) (hn : OtherBranch D) :
    Simple D := by
  intro α e k
  have start := tag e (Restrict.input fun a => (e a).input)
  apply (Flow.word start).seq
  apply Flow.branch (fun a => (e a).present)
  · let z := fun a : {a // (e a).present = true} => e a.val
    exact principal_flow D L z k hl hp (fun a => (z a).x.origin.get a.property)
      (fun a => (Option.some_get a.property).symm)
  · let z := fun a : {a // (e a).present = false} => e a.val
    have hv (a) : (z a).x.origin = none := by
      have h : (z a).x.origin.isSome = false := a.property
      cases ht : (z a).x.origin with
      | none => rfl
      | some w => rw [ht] at h; contradiction
    exact hn (fun a => ⟨z a,(z a).x.origin_none (hv a)⟩) k

end GI.RAM.First.Quartic.Inflation.Affine.Descent
