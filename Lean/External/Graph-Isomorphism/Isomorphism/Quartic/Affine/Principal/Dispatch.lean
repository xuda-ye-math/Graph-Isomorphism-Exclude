module

public import Isomorphism.Quartic.Affine.Principal.Push
public import GIMachine.Quartic.Affine.Principal.Issue
public import GIMachine.Quartic.Affine.Principal.Return

@[expose] public section

/-!
# One uniform traversal step

The first bit selects forward or backward motion. Forward motion runs
the layer search, then dispatches on the two result bits. Backward
motion dispatches on the stack tag and the kind of the pending answer.
All branches preserve both the caller's degree and its allowance.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Principal

open Formula Image GI.Faithful GI.Vector.Affine
open Descent GI.RAM.Quartic.Aligned.Common GI.RAM.QuarticProjection.Inflation.Linear


namespace Collect

open GI.Vector.Affine.Frame Control

variable {i a : ℕ} (H : ∀ d, GI.Simple.ExceptionalAut.{0} d a)

def restrictionRule (i : ℕ) : Relation :=
  Control.row (fun q : RestrictionCase i => q.z.d) (fun q => q.z.cap)
    RestrictionCase.input RestrictionCase.output

def quietRule (i a : ℕ) : Relation :=
  Control.row (fun q : Quiet i => q.z.d) (fun q => q.z.cap)
    Quiet.input (fun q => q.output a)

def forward (i : ℕ) : Relation :=
  Control.sequence (Control.row (fun q : Query i => q.z.d) (fun q => q.z.cap) Query.input Query.issue)
    (Control.either (Control.either (perfectRule i H) (abelianRule i a))
      (Control.either (restrictionRule i) (quietRule i a)))

def stable : Relation := fun _ _ x y => y = false :: x

def backward (i a : ℕ) : Relation :=
  Control.sequence (Control.row Restore.d Restore.cap Restore.input Restore.output)
    (Control.either (Control.either (Control.row (fun q : Pop a i => q.z.d) (fun q => q.z.cap) Pop.input Pop.output)
      (Control.row Drop.d Drop.cap Drop.input Drop.output)) stable)

theorem stable_runs : Runs stable := by
  intro α e n u v h k
  apply Flow.word
  exact ((Word.bit _ false).append (Restrict.input u)).congr fun i => (h i).symm

theorem forward_runs (adv : Advances i H) (join : Assembles) : Runs (forward H i) := by
  unfold forward restrictionRule quietRule
  refine Runs.then_do (from_formula ?_) (Runs.branch
    (Runs.branch (run_perfect adv) (run_abelian adv))
    (Runs.branch (from_formula ?_) (from_formula ?_)))
  · exact fun f h => issue_word f h
  · exact fun f h => restriction_word f h
  · exact fun f h => quiet_word join a f h

theorem backward_runs (join : Assembles) : Runs (backward i a) := by
  unfold backward
  refine Runs.then_do (from_formula ?_) (Runs.branch
    (Runs.branch (from_formula ?_) (from_formula ?_)) stable_runs)
  · exact fun f h => restore_word f h
  · exact fun f h => pop_word join f h
  · exact fun f h => drop_word f h

variable (z : Leaf i) {K : z.M.NormalNode}
    (s : Trail z.M a (z.d+2+Nat.clog 2 z.N) K)

theorem dispatch_accept (l : z.M.LayerDecision K) :
    Control.either (Control.either (perfectRule i H) (abelianRule i a))
      (Control.either (restrictionRule i) (quietRule i a)) z.d z.cap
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

theorem dispatch_seek :
    forward H i z.d z.cap (port (s.word z.u) (gens z.u K) z.input)
      ((step (H z.d) z.hs z.hn (.seek s)).word z.u z.input) := by
  let q : Query i := ⟨z,K,s.word z.u⟩
  exact ⟨q.issue,⟨q,rfl,rfl,rfl,rfl⟩,dispatch_accept H z s q.decision⟩

theorem dispatch_back (b : z.M.Outcome K a (z.d+2+Nat.clog 2 z.N)) :
    backward i a z.d z.cap (port (s.word z.u) (outcome z.u b) z.input)
      ((returnStep z.hs z.hn s b).word z.u z.input) := by
  let q : Restore := ⟨z.d,z.cap,s.word z.u,outcome z.u b,z.input⟩
  refine ⟨q.output,⟨q,rfl,rfl,rfl,rfl⟩,?_⟩
  cases s with
  | empty => rfl
  | @push k s A =>
    cases b with
    | packed b =>
      exact ⟨(⟨z,k,s.word z.u,A,b⟩ : Pop a i),rfl,rfl,rfl,rfl⟩
    | restrict r =>
      exact ⟨(⟨z.d,z.cap,s.word z.u,false :: record z.u r.toRestriction,
        z.input,advanceCode z.u A⟩ : Drop),rfl,rfl,rfl,rfl⟩

theorem dispatch_step (y : State z.M a (z.d+2+Nat.clog 2 z.N)) :
    Control.either (forward H i) (backward i a) z.d z.cap (y.word z.u z.input)
      ((step (H z.d) z.hs z.hn y).word z.u z.input) := by
  cases y with
  | seek s => exact dispatch_seek H z s
  | back s b => exact dispatch_back z s b

end Collect
end GI.RAM.First.Quartic.Inflation.Affine.Principal
