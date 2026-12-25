module

public import GIReduce.Abelian.Types.Ordinary.Promote
public import GIReduce.Bound.Ordinary.Nonprincipal.RaisedEquation

@[expose] public section

/-!
# The principal branch for a raised frame

Promotion changes only the location of the ordinary table. The
homogeneous children, preliminary chart and fourth powers use the
same estimates as in the current frame.
-/

noncomputable section

namespace GI.Faithful.Ordinary.Elementary.Task

open GI.Faithful.Layer GI.Vector.Affine GI.Abelian.Types
open GI.Vector.Affine.Frame.Types
open scoped IsMulCommutative GI.Faithful.Layer.Slice

variable {d k : ℕ} {j : Internal d} {hd : 5 ≤ d}
    {B U : Slice (j.single hd).J} [v : B.VectorLayer U]
    (q : Task B U k) (F : Ordinary.Frame j)
    (hu : U.group ≤ F.kernel) (ha : ¬ q.topOnly F) (he : F.Exact)

open GI.Bound GI.Tables GI.FiniteAlgebra.Transport

variable {c : Rules} {r : Rates} (H : Matching.Support c r Available.extent j)
    (T : Tables.Reduction r d)

open GI.Tasks GI.Faithful.Ordinary.Frame

universe n i

variable {u : Internal d} {R : Ordinary.Frame u} {C : Rules}
    {𝔅 : GI.Tasks.Branch.{n,i,0}} {z : 𝔅.Node}
    {p : Monomial} {e : ℕ} (scope : R.Raised F p e)
    (permit : RulesWithin u (Raised.TopService.budget c p e) C)
    (go : 𝔅.Calls (fun p : R.Request C => p.val.Reply) z)

variable (A : q.LinearPorts F hu ha 𝔅 z) (ht : T.Correct) (hp : T.Priced)

variable (x : q.leaf.frame.V) (hx : q.leaf.job.origin = some x)

def raisedController (guard : Prop) :
    GI.Tasks.Branch.Fragment go q.Reply q.Good guard 0
      (Nat.clog 2 (Nat.card q.leaf.frame.V))
      ((Available.work r).eval (Scales.mk d).F j.measure)
      ((Available.calls r).eval (Scales.mk d).P j.measure) := by
  let S := q.raisedSeries F hu ha he H T scope permit go A ht hp
  refine S.compose (q.runStamped F hu ha he x) ?_ ?_ ?_ ?_ ?_
  · exact fun f _ => q.stamped_guards F hu ha he x (S.answer f)
      (q.raisedSeries_short F hu ha he H T scope permit go A ht hp f)
  · exact fun f _ => q.stamped_correct F hu ha he x (S.answer f) hx
  · intro f _
    rw [q.stamped_local,Nat.zero_add]
    exact q.stamped_price F hu ha he x (S.answer f) _
  · exact fun f _ => q.stamped_price F hu ha he x (S.answer f) _
  · exact fun f _ => q.stamped_fourth F hu ha he x (S.answer f)

def raisedLinearFragment (guard : Prop) :
    GI.Tasks.Branch.Fragment go q.Reply q.Good guard 0
      (Nat.clog 2 (Nat.card q.leaf.frame.V))
      ((LinearSolver.work r).eval (Scales.mk d).F j.measure)
      ((LinearSolver.calls r).eval (Scales.mk d).P j.measure) :=
  ((q.raisedController F hu ha he H T scope permit go A ht hp x hx guard).charge
    (q.principalFee F hu ha r)).price
    ((Nat.add_le_add_right (q.principalFee_bound F hu ha r) _).trans
      (Monomial.plus_eval _ _ (Scales.mk d).F_pos ((by decide : 2 ≤ 16).trans j.min_measure)))
    le_rfl

end GI.Faithful.Ordinary.Elementary.Task

namespace GI.Faithful.Ordinary.Frame.Equation

open GI.Bound GI.Tables GI.Vector.Affine GI.Faithful.Ordinary.Elementary GI.Tasks
open scoped IsMulCommutative GI.Faithful.Layer.Slice

universe n i

variable {d k a : ℕ} {j u : Internal d} {hd : 5 ≤ d} {F : Ordinary.Frame j}
    {R : Ordinary.Frame u} {C c : Rules} {r : Rates}
    {𝔅 : GI.Tasks.Branch.{n,i,0}} {z : 𝔅.Node}
    (x : F.Equation hd k) (he : F.Exact)
    (H : Matching.Support c r Available.extent j) (T : Tables.Reduction r d)
    {p : Monomial} {e : ℕ} (scope : R.Raised F p e)
    (permit : RulesWithin u (Raised.TopService.budget c p e) C)
    (go : 𝔅.Calls (fun p : R.Request C => p.val.Reply) z)

variable (A : x.LinearPorts 𝔅 z) (ht : T.Correct) (hp : T.Priced)
    (v : x.source.request.task.leaf.frame.V) (hv : x.source.request.task.leaf.job.origin = some v)

def raisedLinearBody :
    x.Part go ((LinearSolver.work r).eval (Scales.mk d).F j.measure)
      ((LinearSolver.calls r).eval (Scales.mk d).P j.measure) :=
  letI := x.intervalTest
  if h : x.Inside then
    x.source.request.task.raisedLinearFragment F x.source.inside x.live he H T scope permit go
      (A h) ht hp v hv x.Inside
  else
    GI.Tasks.Branch.Fragment.terminal go (.done none)
      (fun _ hh => (h hh).elim) (fun _ _ => Nat.zero_le _) (fun _ _ => Nat.zero_le _)

def raisedLinear :
    x.Part go ((LinearSolver.equationWork r).eval (Scales.mk d).F j.measure)
      ((LinearSolver.calls r).eval (Scales.mk d).P j.measure) :=
  ((x.raisedLinearBody he H T scope permit go A ht hp v hv).charge (x.intervalFee r)).price
    (by
      apply le_trans _ (Monomial.plus_eval _ _ (Scales.mk d).F_pos
        ((by decide : 2 ≤ 16).trans j.min_measure))
      refine Nat.add_le_add_right ?_ _
      rw [Monomial.eval,pow_zero,one_mul]
      exact x.intervalFee_bound r) le_rfl

def raisedContinuation {work calls : ℕ}
    (hw : (LinearSolver.equationWork r).eval (Scales.mk d).F j.measure ≤ work)
    (hc : (LinearSolver.calls r).eval (Scales.mk d).P j.measure ≤ calls) :
    x.LinearPart go work calls :=
  fun y hy _ _ => (x.raisedLinear he H T scope permit go A ht hp y hy).price hw hc

end GI.Faithful.Ordinary.Frame.Equation
