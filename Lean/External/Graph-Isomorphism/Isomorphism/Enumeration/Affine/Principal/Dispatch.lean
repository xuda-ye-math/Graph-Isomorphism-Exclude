module

public import Isomorphism.Quartic.Affine.Principal.Dispatch
public import GIMachine.Enumeration.Affine.Descent.Problem
public import GIReduce.Bound.Enumeration.Inflation.Scale
public import Isomorphism.Enumeration.Affine.Advance.Interface
public import Isomorphism.Enumeration.Affine.Principal.Push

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

def enumerationRestrictionRule (i : ℕ) : Relation :=
  Control.row (fun q : RestrictionCase i => q.z.d) (fun q => q.z.enumerationCap)
    RestrictionCase.input RestrictionCase.output

def enumerationQuietRule (i a : ℕ) : Relation :=
  Control.row (fun q : Quiet i => q.z.d) (fun q => q.z.enumerationCap)
    Quiet.input (fun q => q.output a)

def enumerationForward (i : ℕ) : Relation :=
  Control.sequence (Control.row (fun q : Query i => q.z.d) (fun q => q.z.enumerationCap) Query.input Query.issue)
    (Control.either (Control.either (enumerationPerfectRule i H) (enumerationAbelianRule i a))
      (Control.either (enumerationRestrictionRule i) (enumerationQuietRule i a)))

def enumerationBackward (i a : ℕ) : Relation :=
  Control.sequence (Control.row Restore.d Restore.cap Restore.input Restore.output)
    (Control.either (Control.either (Control.row (fun q : Pop a i => q.z.d) (fun q => q.z.enumerationCap) Pop.input Pop.output)
      (Control.row Drop.d Drop.cap Drop.input Drop.output)) stable)

theorem forward_runs_enumeration (adv : EnumerationAdvances i H) (join : Assembles) : Runs (enumerationForward H i) := by
  unfold enumerationForward enumerationRestrictionRule enumerationQuietRule
  refine Runs.then_do (from_formula ?_) (Runs.branch
    (Runs.branch (run_perfect_enumeration adv) (run_abelian_enumeration adv))
    (Runs.branch (from_formula ?_) (from_formula ?_)))
  · exact fun f h => issue_word f h
  · exact fun f h => restriction_word f h
  · exact fun f h => quiet_word join a f h

theorem backward_runs_enumeration (join : Assembles) : Runs (enumerationBackward i a) := by
  unfold enumerationBackward
  refine Runs.then_do (from_formula ?_) (Runs.branch
    (Runs.branch (from_formula ?_) (from_formula ?_)) stable_runs)
  · exact fun f h => restore_word f h
  · exact fun f h => pop_word join f h
  · exact fun f h => drop_word f h

variable (z : Leaf i) {K : z.M.NormalNode}
    (s : Trail z.M a (z.d+2+Nat.clog 2 z.N) K)

theorem dispatch_accept_enumeration (l : z.M.LayerDecision K) :
    Control.either (Control.either (enumerationPerfectRule i H) (enumerationAbelianRule i a))
      (Control.either (enumerationRestrictionRule i) (enumerationQuietRule i a)) z.d z.enumerationCap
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

theorem dispatch_seek_enumeration :
    enumerationForward H i z.d z.enumerationCap (port (s.word z.u) (gens z.u K) z.input)
      ((step (H z.d) z.hs z.hn (.seek s)).word z.u z.input) := by
  let q : Query i := ⟨z,K,s.word z.u⟩
  exact ⟨q.issue,⟨q,rfl,rfl,rfl,rfl⟩,dispatch_accept_enumeration H z s q.decision⟩

theorem dispatch_back_enumeration (b : z.M.Outcome K a (z.d+2+Nat.clog 2 z.N)) :
    enumerationBackward i a z.d z.enumerationCap (port (s.word z.u) (outcome z.u b) z.input)
      ((returnStep z.hs z.hn s b).word z.u z.input) := by
  let q : Restore := ⟨z.d,z.enumerationCap,s.word z.u,outcome z.u b,z.input⟩
  refine ⟨q.output,⟨q,rfl,rfl,rfl,rfl⟩,?_⟩
  cases s with
  | empty => rfl
  | @push k s A =>
    cases b with
    | packed b =>
      exact ⟨(⟨z,k,s.word z.u,A,b⟩ : Pop a i),rfl,rfl,rfl,rfl⟩
    | restrict r =>
      exact ⟨(⟨z.d,z.enumerationCap,s.word z.u,false :: record z.u r.toRestriction,
        z.input,advanceCode z.u A⟩ : Drop),rfl,rfl,rfl,rfl⟩

theorem dispatch_step_enumeration (y : State z.M a (z.d+2+Nat.clog 2 z.N)) :
    Control.either (enumerationForward H i) (enumerationBackward i a) z.d z.enumerationCap (y.word z.u z.input)
      ((step (H z.d) z.hs z.hn y).word z.u z.input) := by
  cases y with
  | seek s => exact dispatch_seek_enumeration H z s
  | back s b => exact dispatch_back_enumeration z s b

end Collect
end GI.RAM.First.Quartic.Inflation.Affine.Principal
