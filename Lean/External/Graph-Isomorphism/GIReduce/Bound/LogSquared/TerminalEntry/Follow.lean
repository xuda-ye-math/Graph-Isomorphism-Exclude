module

public import GIReduce.Bound.LogSquared.TerminalEntry.Stage
public import GIReduce.Bound.LogSquared.TerminalEntry.Cuts

@[expose] public section

/-!
# Following the quotient only after checking both membership tests
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.TerminalEntry
open GI.Bound GI.Tasks GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.Vector.Homogeneous GI.FiniteAlgebra.Transport
open Track GI.Faithful.Ordinary.Frame.Mixed
open GI.Vector.Homogeneous.Relative GI.Faithful.Ordinary.Frame.Quartic.Threshold
variable {d e p u w v l t work calls : ℕ} {j : Internal d} {R : Frame j} {c : Rules}
    [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {N : GI.Vector.Affine.Frame.{0,0} p P d}
    {A : Relative N u w v} {C : Split.Cyclic A.top.ker d u} (S : A.LiftList C)
open Focused

open GI.Tables Terminal
variable {L : Type} [Group L] {μ : N.G →* L} {M : GI.Vector.Affine.Frame.{0,0} p P d}
open GI.Vector.Source GI.FiniteAlgebra.Transport
variable {n : ℕ} (i : Subframe N μ M) (x : GI.Vector.Affine.Job M) (Y : M.Cut)

abbrev Run (R : Frame j) (c : Rules) (l t n work calls : ℕ) (x : GI.Vector.Affine.Job M) :=
  Stage R c l t x.Exact (Descent.nodes M.dimension * (n^257 + work)) (M.dimension * calls)

abbrev Next (R : Frame j) (c : Rules) (l t n work calls : ℕ) :=
  ∀ (b : GeneratorCoset M.G), b.generators.length ≤ Nat.card P * Nat.card P →
    μ.ker ≤ (listGroup b.generators).map i.into →
    ∀ h : (x.quotient Y).Valid b, Run R c l t n work calls (x.checkedResidual Y b h)

def follow (hx : i.Silent x) (D : Descent.Denominator N μ)
    (next : Next i x Y R c l t n work calls) (a : Y.upper.Clipped) :
    Stage R c l t (fun b => (x.quotient Y).Exact a → x.Exact b)
      (Descent.nodes Y.lower.dimension * (n^257 + work))
      (Y.lower.dimension * calls) := by
  match he : a.data with
  | none =>
    refine (Stage.done M.reject ?_)
    intro ha
    rw [GI.Vector.Affine.Job.Exact,he] at ha
    exact (x.noQuotient Y ha.symm).correct
  | some b =>
    have exact_of (ha : (x.quotient Y).Exact a) : b.solutions = (x.quotient Y).solutions := by
      rw [GI.Vector.Affine.Job.Exact,he] at ha
      exact ha
    if h : (x.quotient Y).Valid b then
      if h' : i.permits D.gens b.generators then
        let ht := (i.permits_iff D.gens D.generated _).mp h'
        refine (next b (a.short b he) ht h).map (GI.Vector.Affine.Job.liftClipped Y b) ?_
        intro z hz ha
        exact x.restored_exact Y b h (exact_of ha) z hz
      else
        refine (Stage.done M.reject ?_)
        intro ha
        exact False.elim (h' ((i.permits_iff D.gens D.generated _).mpr
          ((i.upper Y).contains _ (i.upper_silent x hx Y) b (exact_of ha))))
    else
      refine (Stage.done M.reject ?_)
      intro ha
      exact False.elim (h (((x.quotient Y).valid_iff _).mpr (exact_of ha).le))

end GI.LogSquared.Wide.TerminalEntry
end
