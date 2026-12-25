module

public import Isomorphism.SingleExponential.Affine.Seed.Semantic
public import Isomorphism.Quartic.Affine.Nonprincipal.Read
public import GIMachine.SingleExponential.Affine.Descent.Problem
public import GIReduce.Bound.SingleExponential.Inflation.Scale
public import Isomorphism.SingleExponential.Affine.Induced.Interface
public import Isomorphism.SingleExponential.Affine.Induced.Pull
public import Isomorphism.SingleExponential.Affine.Nonprincipal.Backend
public import Isomorphism.SingleExponential.Affine.Seed.Chart
public import Isomorphism.SingleExponential.Affine.Seed.Flow
public import Isomorphism.SingleExponential.Affine.Short.Interface
public import Isomorphism.SingleExponential.Affine.Short.Provider

@[expose] public section

/-!
# The perfect affine branch from one short-domain intersection solver
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Seed

open Formula GI.Vector.Affine GI.SingleExponential Nonprincipal
open GI.RAM.QuarticProjection.Inflation.Linear

variable {i b : ℕ} (aux : Solver) (ha : Physical aux) (H : ∀ d, GI.Simple.ExceptionalAut.{0} d b)

include ha

theorem singleExponentialQueryWord {α : Type} {Γ : Context α} (z : α → PerfectCase i)
    (hx : Word Γ (fun a => (z a).input)) (hd : Num Γ (fun a => (z a).d))
    (hw : Num Γ (fun a => workScale (z a).d)) :
    Word Γ (fun a => ((z a).singleExponentialQuery aux H).input) := by
  obtain ⟨_,hz,hl,hu,hg⟩ := PerfectCase.read z hx
  have t : Input Γ (M := fun a => (z a).M) (fun a => (z a).u)
      (fun a => (z a).x) (fun a => (z a).w) :=
    ⟨fun a => ⟨(z a).view⟩,hz.degree,hz.perms,hl,hu,hg⟩
  exact t.singleExponentialPrepare (fun a => H (z a).d) (fun a => (z a).hs) (fun a => (z a).noOrigin)
    aux ha hz hd (fun a => (z a).hd) hw

theorem singleExponentialQuery :
    Descent.Routine (fun z : PerfectCase i => z.d) (fun z => z.singleExponentialCap)
      PerfectCase.input (fun z => (z.singleExponentialQuery aux H).input) := by
  intro α z k
  apply singleExponentialScaled (d := fun a => (z a).d) (N := fun a => (z a).N) i _ _
    (fun a => (z a).hd) (fun a => (z a).h.large)
  intro Γ hx hd hw
  exact singleExponentialQueryWord aux ha H z hx hd hw

theorem singleExponentialFromPull {E : Short.Engine} (pull : Induced.SingleExponentialPulls i (Short.power b i + 1) E) :
    (Semantic.singleExponential aux i E H).backend.singleExponentialRoutine := by
  intro α z k
  have invoke := pull (fun a => (z a).singleExponentialQuery aux H) k
  exact (singleExponentialQuery aux ha H z k).seq
    (invoke.congr (fun _ => rfl) (fun a => (z a).singleExponentialQuery_output aux H E))

theorem singleExponentialRoutine {E : Short.Engine}
    (h : Descent.SingleExponentialIntersections i (Short.power b i + 1) E) :
    (Semantic.singleExponential aux i E H).backend.singleExponentialRoutine :=
  singleExponentialFromPull aux ha H (Induced.singleExponentialPulls h)

theorem singleExponentialConcrete (i : ℕ) :
    (Semantic.singleExponential aux i GI.Quartic.Inflation.engine H).backend.singleExponentialRoutine :=
  singleExponentialRoutine aux ha H (Descent.singleExponentialIntersections i (Short.power b i + 1))

end GI.RAM.First.Quartic.Inflation.Affine.Seed
