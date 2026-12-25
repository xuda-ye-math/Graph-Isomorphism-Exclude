module

public import Isomorphism.Quartic.Affine.Seed.Result
public import GIMachine.Enumeration.Affine.Descent.Problem
public import GIReduce.Bound.Enumeration.Inflation.Scale
public import Isomorphism.Enumeration.Affine.Induced.Interface
public import Isomorphism.Enumeration.Affine.Induced.Pull
public import Isomorphism.Enumeration.Affine.Nonprincipal.Backend
public import Isomorphism.Enumeration.Affine.Seed.Chart
public import Isomorphism.Enumeration.Affine.Seed.Flow
public import Isomorphism.Enumeration.Affine.Short.Interface
public import Isomorphism.Enumeration.Affine.Short.Provider

@[expose] public section

/-!
# The perfect affine branch from one short-domain intersection solver
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Seed

open Formula GI.Vector.Affine GI.Enumeration Nonprincipal
open GI.RAM.QuarticProjection.Inflation.Linear

variable {i b : ℕ} (main : GI.CFSG.Factors) (H : ∀ d, GI.Simple.ExceptionalAut.{0} d b)

include main

theorem enumerationQueryWord {α : Type} {Γ : Context α} (z : α → PerfectCase i)
    (hx : Word Γ (fun a => (z a).input)) (hd : Num Γ (fun a => (z a).d))
    (hw : Num Γ (fun a => workScale (z a).d)) :
    Word Γ (fun a => ((z a).query H).input) := by
  obtain ⟨_,hz,hl,hu,hg⟩ := PerfectCase.read z hx
  have t : Input Γ (M := fun a => (z a).M) (fun a => (z a).u)
      (fun a => (z a).x) (fun a => (z a).w) :=
    ⟨fun a => ⟨(z a).view⟩,hz.degree,hz.perms,hl,hu,hg⟩
  exact t.enumerationPrepare (fun a => H (z a).d) (fun a => (z a).hs) (fun a => (z a).noOrigin)
    main hz hd (fun a => (z a).hd) hw

theorem enumerationQuery :
    Descent.Routine (fun z : PerfectCase i => z.d) (fun z => z.enumerationCap)
      PerfectCase.input (fun z => (z.query H).input) := by
  intro α z k
  apply enumerationScaled (d := fun a => (z a).d) (N := fun a => (z a).N) i _ _
    (fun a => (z a).hd) (fun a => (z a).h.large)
  intro Γ hx hd hw
  exact enumerationQueryWord main H z hx hd hw

theorem enumerationFromPull {E : Short.Engine} (pull : Induced.EnumerationPulls i (Short.power b i + 1) E) :
    (Semantic.direct i E H).backend.enumerationRoutine := by
  intro α z k
  have invoke := pull (fun a => (z a).query H) k
  exact (enumerationQuery main H z k).seq
    (invoke.congr (fun _ => rfl) (fun a => (z a).query_output H E))

theorem enumerationRoutine {E : Short.Engine}
    (h : Descent.EnumerationIntersections i (Short.power b i + 1) E) :
    (Semantic.direct i E H).backend.enumerationRoutine :=
  enumerationFromPull main H (Induced.enumerationPulls h)

theorem enumerationConcrete (i : ℕ) :
    (Semantic.direct i GI.Quartic.Inflation.engine H).backend.enumerationRoutine :=
  enumerationRoutine main H (Descent.enumerationIntersections i (Short.power b i + 1))

end GI.RAM.First.Quartic.Inflation.Affine.Seed
