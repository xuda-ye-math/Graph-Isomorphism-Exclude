module

public import Isomorphism.Quartic.Affine.Principal.Dispatch
public import GIMachine.SingleExponential.Affine.Descent.Problem
public import GIReduce.Bound.SingleExponential.Inflation.Scale
public import Isomorphism.SingleExponential.Affine.Advance.Interface
public import Isomorphism.SingleExponential.Affine.Principal.Push

@[expose] public section

/-!
# One uniform traversal step
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Principal

open Formula Image GI.Faithful GI.Vector.Affine
open Descent GI.RAM.Quartic.Aligned.Common GI.RAM.QuarticProjection.Inflation.Linear

namespace Collect

open GI.Vector.Affine.Frame Control

variable {i a : ℕ} (H : ∀ d, GI.Simple.ExceptionalAut.{0} d a)

def singleExponentialRestrictionRule (i : ℕ) : Relation :=
  Control.row (fun q : RestrictionCase i => q.z.d) (fun q => q.z.singleExponentialCap)
    RestrictionCase.input RestrictionCase.output

def singleExponentialQuietRule (i a : ℕ) : Relation :=
  Control.row (fun q : Quiet i => q.z.d) (fun q => q.z.singleExponentialCap)
    Quiet.input (fun q => q.output a)

def singleExponentialForward (i : ℕ) : Relation :=
  Control.sequence (Control.row (fun q : Query i => q.z.d) (fun q => q.z.singleExponentialCap) Query.input Query.issue)
    (Control.either (Control.either (singleExponentialPerfectRule i H) (singleExponentialAbelianRule i a))
      (Control.either (singleExponentialRestrictionRule i) (singleExponentialQuietRule i a)))

def singleExponentialBackward (i a : ℕ) : Relation :=
  Control.sequence (Control.row Restore.d Restore.cap Restore.input Restore.output)
    (Control.either (Control.either (Control.row (fun q : Pop a i => q.z.d) (fun q => q.z.singleExponentialCap) Pop.input Pop.output)
      (Control.row Drop.d Drop.cap Drop.input Drop.output)) stable)

theorem forward_runs_singleExponential (adv : SingleExponentialAdvances i H) (join : Assembles) : Runs (singleExponentialForward H i) := by
  unfold singleExponentialForward singleExponentialRestrictionRule singleExponentialQuietRule
  refine Runs.then_do (from_formula ?_) (Runs.branch
    (Runs.branch (run_perfect_singleExponential adv) (run_abelian_singleExponential adv))
    (Runs.branch (from_formula ?_) (from_formula ?_)))
  · exact fun f h => issue_word f h
  · exact fun f h => restriction_word f h
  · exact fun f h => quiet_word join a f h

theorem backward_runs_singleExponential (join : Assembles) : Runs (singleExponentialBackward i a) := by
  unfold singleExponentialBackward
  refine Runs.then_do (from_formula ?_) (Runs.branch
    (Runs.branch (from_formula ?_) (from_formula ?_)) stable_runs)
  · exact fun f h => restore_word f h
  · exact fun f h => pop_word join f h
  · exact fun f h => drop_word f h

variable (z : Leaf i) {K : z.M.NormalNode}
    (s : Trail z.M a (z.d+2+Nat.clog 2 z.N) K)

theorem dispatch_accept_singleExponential (l : z.M.LayerDecision K) :
    Control.either (Control.either (singleExponentialPerfectRule i H) (singleExponentialAbelianRule i a))
      (Control.either (singleExponentialRestrictionRule i) (singleExponentialQuietRule i a)) z.d z.singleExponentialCap
      (dispatch (s.word z.u) z.input (gens z.u K) (layerCode z.u l))
      ((accept (H z.d) z.hs z.hn s l).word z.u z.input) := by
  cases l with
  | scalar h =>
    exact ⟨(⟨⟨z,K,s.word z.u⟩,h⟩ : Quiet i),rfl,rfl,rfl,rfl⟩
  | restrict r =>
    exact ⟨(⟨⟨z,K,s.word z.u⟩,r⟩ : RestrictionCase i),rfl,rfl,rfl,rfl⟩
  | abelian l =>
    exact ⟨((⟨z,K,l⟩ : AbelianCase i),s.word z.u),rfl,rfl,rfl,rfl⟩
  | perfect l =>
    exact ⟨((⟨z,K,l⟩ : PerfectCase i),s.word z.u),rfl,rfl,rfl,rfl⟩

theorem dispatch_seek_singleExponential :
    singleExponentialForward H i z.d z.singleExponentialCap (port (s.word z.u) (gens z.u K) z.input)
      ((step (H z.d) z.hs z.hn (.seek s)).word z.u z.input) := by
  let q : Query i := ⟨z,K,s.word z.u⟩
  exact ⟨q.issue,⟨q,rfl,rfl,rfl,rfl⟩,dispatch_accept_singleExponential H z s q.decision⟩

theorem dispatch_back_singleExponential (b : z.M.Outcome K a (z.d+2+Nat.clog 2 z.N)) :
    singleExponentialBackward i a z.d z.singleExponentialCap (port (s.word z.u) (outcome z.u b) z.input)
      ((returnStep z.hs z.hn s b).word z.u z.input) := by
  let q : Restore := ⟨z.d,z.singleExponentialCap,s.word z.u,outcome z.u b,z.input⟩
  refine ⟨q.output,⟨q,rfl,rfl,rfl,rfl⟩,?_⟩
  cases s with
  | empty => rfl
  | @push k s A =>
    cases b with
    | packed b =>
      exact ⟨(⟨z,k,s.word z.u,A,b⟩ : Pop a i),rfl,rfl,rfl,rfl⟩
    | restrict r =>
      exact ⟨(⟨z.d,z.singleExponentialCap,s.word z.u,false :: record z.u r.toRestriction,
        z.input,advanceCode z.u A⟩ : Drop),rfl,rfl,rfl,rfl⟩

theorem dispatch_step_singleExponential (y : State z.M a (z.d+2+Nat.clog 2 z.N)) :
    Control.either (singleExponentialForward H i) (singleExponentialBackward i a) z.d z.singleExponentialCap (y.word z.u z.input)
      ((step (H z.d) z.hs z.hn y).word z.u z.input) := by
  cases y with
  | seek s => exact dispatch_seek_singleExponential H z s
  | back s b => exact dispatch_back_singleExponential z s b

end Collect
end GI.RAM.First.Quartic.Inflation.Affine.Principal
