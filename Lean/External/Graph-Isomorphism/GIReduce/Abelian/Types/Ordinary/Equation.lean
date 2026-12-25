module

public import GIReduce.Abelian.Types.Ordinary.Controller
public import GIReduce.Abelian.Types.Ordinary.Units
public import GIReduce.Bound.Ordinary.Nonprincipal.Equation

@[expose] public section

/-!
# The linear branch of a pending affine equation

Charge the explicit interval test and the principal assembly once.
The caller need supply recursive addresses only for the certified
interval. The equation's own mass absorbs the actual fourth powers.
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
    (L : R.Bridge F C c) (go : 𝔅.Calls (fun p : R.Request C => p.val.Reply) z)

variable (A : q.LinearPorts F hu ha 𝔅 z) (ht : T.Correct) (hp : T.Priced)

def linearFragment (x : q.leaf.frame.V) (hx : q.leaf.job.origin = some x) (guard : Prop) :
    GI.Tasks.Branch.Fragment go q.Reply q.Good guard 0
      (Nat.clog 2 (Nat.card q.leaf.frame.V))
      ((LinearSolver.work r).eval (Scales.mk d).F j.measure)
      ((LinearSolver.calls r).eval (Scales.mk d).P j.measure) :=
  ((q.linearController F hu ha he H T L go A ht hp x hx guard).charge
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
    (L : R.Bridge F C c) (go : 𝔅.Calls (fun p : R.Request C => p.val.Reply) z)

abbrev LinearPorts (𝔅 : GI.Tasks.Branch.{n,i,0}) (z : 𝔅.Node) :=
  x.Inside → x.source.request.task.LinearPorts F x.source.inside x.live 𝔅 z

variable (A : x.LinearPorts 𝔅 z) (ht : T.Correct) (hp : T.Priced)
    (v : x.source.request.task.leaf.frame.V) (hv : x.source.request.task.leaf.job.origin = some v)

def linearBody :
    x.Part go ((LinearSolver.work r).eval (Scales.mk d).F j.measure)
      ((LinearSolver.calls r).eval (Scales.mk d).P j.measure) :=
  letI := x.intervalTest
  if h : x.Inside then
    x.source.request.task.linearFragment F x.source.inside x.live he H T L go (A h) ht hp v hv x.Inside
  else
    GI.Tasks.Branch.Fragment.terminal go (.done none)
      (fun _ hh => (h hh).elim) (fun _ _ => Nat.zero_le _) (fun _ _ => Nat.zero_le _)

def linearFragment :
    x.Part go ((LinearSolver.equationWork r).eval (Scales.mk d).F j.measure)
      ((LinearSolver.calls r).eval (Scales.mk d).P j.measure) :=
  ((x.linearBody he H T L go A ht hp v hv).charge (x.intervalFee r)).price
    (by
      apply le_trans _ (Monomial.plus_eval _ _ (Scales.mk d).F_pos
        ((by decide : 2 ≤ 16).trans j.min_measure))
      refine Nat.add_le_add_right ?_ _
      rw [Monomial.eval,pow_zero,one_mul]
      exact x.intervalFee_bound r) le_rfl

end GI.Faithful.Ordinary.Frame.Equation
