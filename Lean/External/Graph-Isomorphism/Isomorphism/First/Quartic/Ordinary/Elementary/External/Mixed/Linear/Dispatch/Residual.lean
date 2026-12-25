module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Linear.Dispatch.Point
public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Linear.Dispatch.Conjugate

@[expose] public section

/-!
# Reading the residual affine input

Once both endpoint problems have succeeded, the restricted group
stabilizes the projection window. The proof of stability is used only
to form the quotient action. Its matrices and both lifted points are
computed from the original rows and the cut.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.LinearRAM

open Formula Image GI.RAM.Quartic
open GI.RAM.Quartic.Aligned.Common
open GI.FiniteAlgebra.Transport

open GI.FiniteAlgebra
open GI.FiniteAlgebra.Dispatch (lift)
open EndSpace (ambient)

namespace Job

variable (X : Job) (C : X.N.Cut) (ok : ∀ g, g ∈ X.request.endpoints C)

def factor : Factor (ambient X.toFrame) :=
  ⟨X.request.constraints C,X.request.stable C ok⟩

def residual : Solvable.Job :=
  point (X.factor C ok).space
    ((X.factor C ok).U.mkQ (lift X.N.coords X.request.rs C.rows))
    ((X.factor C ok).U.mkQ (lift X.N.coords X.request.ts C.rows))

end Job

variable {α : Type} {Γ : Formula.Context α} {X : α → Job}

namespace Input

variable (h : Input Γ X)
    (C : ∀ i, (X i).N.Cut) (hc : Word Γ (fun i => (X i).rows (C i).rows))
    (ok : ∀ i g, g ∈ (X i).request.endpoints (C i))
include h hc

theorem constraints :
    Word Γ (fun i => EndSpace.ops (X i).toFrame ((X i).request.constraints (C i))) := by
  let rs := fun i => (X i).request.rs
  let l := fun i => (C i).rows
  let c := fun i => (X i).N.coords
  have hi := Elimination.intersect (p := fun i => (X i).p) (V := fun i => (X i).N.V)
    c rs l h.prime h.width h.source hc
  exact EndSpace.window h.toData (fun i => rs i ++ l i)
    (fun i => RowSpace.intersect (c i) (rs i) (l i))
    (Elimination.append_rows h.source hc) hi

theorem residual :
    Solvable.Input Γ (fun i => (X i).residual (C i) (ok i)) := by
  let M := fun i => (X i).factor (C i) (ok i)
  have v := EndSpace.visible h.toData
  have hw := h.constraints C hc
  have left := EndSpace.projection h.toData (fun i => (X i).request.rs)
    (fun i => (C i).rows) h.source hc
  have right := EndSpace.projection h.toData (fun i => (X i).request.ts)
    (fun i => (C i).rows) h.target hc
  let t := fun i => lift (X i).N.coords (X i).request.rs (C i).rows
  let u := fun i => lift (X i).N.coords (X i).request.ts (C i).rows
  exact point_visible (Factor.visible v M hw)
    (fun i => (M i).U.mkQ (t i)) (fun i => (M i).U.mkQ (u i))
    (Factor.projectRow v M hw t left) (Factor.projectRow v M hw u right)

end Input

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.LinearRAM
