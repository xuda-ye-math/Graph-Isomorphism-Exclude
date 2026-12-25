module

public import GITheory.FPT.Classification
public import GITheory.FPT.Estimates
public import Isomorphism.Quartic.Affine.Seed.Chart
public import Isomorphism.Quartic.Affine.Seed.Flow
public import Isomorphism.Quartic.Affine.Nonprincipal.Direct.Semantic
public import Isomorphism.Quartic.Affine.Nonprincipal.Read
public import Isomorphism.Quartic.Affine.Induced.Pull
public import Isomorphism.Quartic.Affine.Short.Provider

@[expose] public section

/-!
# The perfect affine branch from one short-domain intersection solver

The diagonal input is computed from the seed and the original affine
packet. It includes the actual ordered answer of every local search.
The pullback restores the full cover, including its invisible kernel.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Seed

open Formula GI.Vector.Affine GI.Quartic Nonprincipal
open GI.RAM.QuarticProjection.Inflation.Linear

variable {i b : ℕ} (H : ∀ d, GI.Simple.ExceptionalAut.{0} d b)

theorem queryWord {α : Type} {Γ : Context α} (z : α → PerfectCase i)
    (hx : Word Γ (fun a => (z a).input)) (hd : Num Γ (fun a => (z a).d))
    (hw : Num Γ (fun a => workScale (z a).d)) :
    Word Γ (fun a => ((z a).query H).input) := by
  obtain ⟨_,hz,hl,hu,hg⟩ := PerfectCase.read z hx
  have t : Input Γ (M := fun a => (z a).M) (fun a => (z a).u)
      (fun a => (z a).x) (fun a => (z a).w) :=
    ⟨fun a => ⟨(z a).view⟩,hz.degree,hz.perms,hl,hu,hg⟩
  exact t.prepare (fun a => H (z a).d) (fun a => (z a).hs) (fun a => (z a).noOrigin)
    hz hd (fun a => (z a).hd) hw

theorem query :
    Descent.Routine (fun z : PerfectCase i => z.d) (fun z => z.cap)
      PerfectCase.input (fun z => (z.query H).input) := by
  intro α z k
  apply scaled (d := fun a => (z a).d) (N := fun a => (z a).N) i _ _
    (fun a => (z a).hd) (fun a => (z a).h.large)
  intro Γ hx hd hw
  exact queryWord H z hx hd hw

theorem fromPull {E : Short.Engine} (pull : Induced.Pulls i (Short.power b i + 1) E) :
    (Semantic.direct i E H).backend.routine := by
  intro α z k
  have invoke := pull (fun a => (z a).query H) k
  exact (query H z k).seq
    (invoke.congr (fun _ => rfl) (fun a => (z a).query_output H E))

theorem routine {E : Short.Engine}
    (h : Descent.Intersections i (Short.power b i + 1) E) :
    (Semantic.direct i E H).backend.routine :=
  fromPull H (Induced.pulls h)

theorem concrete (i : ℕ) :
    (Semantic.direct i GI.Quartic.Inflation.engine H).backend.routine :=
  routine H (Descent.intersections i (Short.power b i + 1))

theorem classified (main : GI.CFSG.Factors) (i : ℕ) :
    (Semantic.direct i GI.Quartic.Inflation.engine (fun _ => main.aut)).backend.routine :=
  concrete (fun _ => main.aut) i

end GI.RAM.First.Quartic.Inflation.Affine.Seed
