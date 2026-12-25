module

public import GIReduce.Bound.Ordinary.Nonprincipal.Rates

@[expose] public section

/-!
# Equation fragments after promotion to the original scope

The perfect branch runs the raised orbit dialogue, including the
interval check. Only a nonzero linear input uses the continuation.
-/

noncomputable section

namespace GI.Faithful.Ordinary.Frame.Equation

open GI.Bound GI.Tables GI.Vector.Affine GI.Faithful.Ordinary.Elementary GI.Tasks
open scoped IsMulCommutative GI.Faithful.Layer.Slice

universe n i

variable {d k a : ℕ} {j u : Internal d} {hd : 5 ≤ d} {F : Ordinary.Frame j}
    {R : Ordinary.Frame u} {C c : Rules} {r : Rates}
    {𝔅 : GI.Tasks.Branch.{n,i,0}} {z : 𝔅.Node}
    (x : F.Equation hd k)
    (w : x.source.request.task.leaf.job.Seed)
    (hn : ¬ Principal x.source.request.task.leaf.frame.action x.source.request.task.leaf.job.f)
    (he : F.Exact) (H : OrbitSolver.Support c r a j) (T : Tables.Reduction r d)
    (h : Simple.ExceptionalAut.{0} d a)
    {p : Monomial} {e : ℕ} (scope : R.Raised F p e)
    (permit : RulesWithin u (Raised.TopService.budget c p e) C)
    (go : 𝔅.Calls (fun p : R.Request C => p.val.Reply) z)

variable (A : x.SeedPorts w hn 𝔅 z) (ht : T.Correct) (hp : T.Priced)

variable [method : GI.Vector.Affine.Job.Seed.Policy d]

def raisedBody :
    x.Part go ((OrbitSolver.combinedWork r a).eval (Scales.mk d).F j.measure)
      ((OrbitSolver.combinedCalls r a).eval (Scales.mk d).P j.measure) :=
  letI := x.intervalTest
  if hx : x.Inside then
    x.source.request.task.orbitRaisedFragment F w hn x.live x.source.inside he H T h
      scope permit go (A hx) ht hp x.Inside
  else
    GI.Tasks.Branch.Fragment.terminal go (.done none)
      (fun _ h => (hx h).elim) (fun _ _ => Nat.zero_le _) (fun _ _ => Nat.zero_le _)

def raisedSeed :
    x.Part go ((OrbitSolver.equationWork r a).eval (Scales.mk d).F j.measure)
      ((OrbitSolver.combinedCalls r a).eval (Scales.mk d).P j.measure) :=
  ((x.raisedBody w hn he H T h scope permit go A ht hp).charge (x.intervalFee r)).price
    (by
      apply le_trans _ (Monomial.plus_eval _ _ (Scales.mk d).F_pos
        ((by decide : 2 ≤ 16).trans j.min_measure))
      refine Nat.add_le_add_right ?_ _
      rw [Monomial.eval,pow_zero,one_mul]
      exact x.intervalFee_bound r) le_rfl

abbrev LinearPart (work calls : ℕ) :=
  ∀ v, x.source.request.task.leaf.job.origin = some v →
    v ≠ 0 → x.source.request.task.leaf.job.target + v ≠ 0 → x.Part go work calls

def raisedShape {work calls : ℕ} (P : x.AllSeedPorts 𝔅 z)
    (hw : (OrbitSolver.equationWork r a).eval (Scales.mk d).F j.measure ≤ work)
    (hc : (OrbitSolver.combinedCalls r a).eval (Scales.mk d).P j.measure ≤ calls)
    (linear : x.LinearPart go work calls) :
    x.Part go work calls :=
  match x.shape with
  | .linear v hv =>
    let hl := x.linear v hv
    linear v hv hl.1 hl.2.1
  | .perfect w hn =>
    (x.raisedSeed w hn he H T h scope permit go (P w hn) ht hp).price hw hc

end GI.Faithful.Ordinary.Frame.Equation
