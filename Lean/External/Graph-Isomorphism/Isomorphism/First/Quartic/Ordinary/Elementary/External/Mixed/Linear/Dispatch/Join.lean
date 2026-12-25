module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Linear.Dispatch.Residual
public import GIMachine.First.Quartic.Projection.Inflation.Solvable.Solver

@[expose] public section

/-!
# Recovering the endpoint stabilizer and solving the residual

The complete generator coset of the two endpoint calls fixes the
subgroup and the translation for the last affine transport. Its
physical answer is shifted back by the very same representative.
The proof of the endpoint specification never contributes bits.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.LinearRAM

open Formula Image GI.RAM.Quartic
open GI.RAM.Quartic.Aligned.Common
open GI.FiniteAlgebra.Transport

open GI.FiniteAlgebra.Dispatch (Result effective)
open GI.Faithful

namespace Job

variable (X : Job) (C : X.N.Cut) (v : GeneratorCoset X.N.G)
    (ok : v.solutions = X.request.endpoints C)

def last : Solvable.Job :=
  (X.restrict v.generators v.rep).residual (C.restrict v.generators)
    (X.request.locked C v ok)

def finish := Result.shift (listGroup v.generators).subtype v.rep (X.last C v ok).solve.answer

theorem join_answer {D : ℕ} (hd : X.N.dimension ≤ D) :
    (X.request.join C (effective X.p X.P) hd v ok).answer = X.finish C v ok := rfl

end Job

namespace Input

variable {α : Type} {Γ : Formula.Context α} {X : α → Job}
    (h : Input Γ X)
    (C : ∀ i, (X i).N.Cut) (hc : Word Γ (fun i => (X i).rows (C i).rows))
    (v : ∀ i, GeneratorCoset (X i).N.G)
    (ok : ∀ i, (v i).solutions = (X i).request.endpoints (C i))
    (hv : Word Γ (fun i => Solvable.reply (X i).act (some (v i))))
include h hc hv

theorem last :
    Solvable.Input Γ (fun i => (X i).last (C i) (v i) (ok i)) := by
  obtain ⟨hs,hw⟩ := Solvable.parts (fun i => (X i).act)
    (fun i => some (v i)) h.degree hv
  have k := h.restrict (fun i => (v i).generators) hs (fun i => (v i).rep) hw
  exact k.residual (fun i => (C i).restrict (v i).generators) hc
    (fun i => (X i).request.locked (C i) (v i) (ok i))

theorem finish :
    Word Γ (fun i => Solvable.reply (X i).act ((X i).finish (C i) (v i) (ok i))) := by
  let x := fun i => (X i).last (C i) (v i) (ok i)
  have hw := (Solvable.parts (fun i => (X i).act) (fun i => some (v i)) h.degree hv).2
  exact Solvable.shift (fun i => (X i).act)
    (fun i => (listGroup (v i).generators).subtype) (fun i => (v i).rep)
    (fun i => (x i).solve.answer) h.degree hw
    (Solvable.solver (h.last C hc v ok hv))

end Input

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.LinearRAM
