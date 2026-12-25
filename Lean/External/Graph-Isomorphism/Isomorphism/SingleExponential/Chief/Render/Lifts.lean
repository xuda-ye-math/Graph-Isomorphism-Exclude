module

public import Isomorphism.SingleExponential.Chief.Render.Matrices
public import Isomorphism.Enumeration.Chief.Columns.Lifts

@[expose] public section

/-!
# Projective matrix families for all mixed generators

The equations need any invertible representative of the required
projective operator. A single ambient matrix supplies its scaling on
every column.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Terminal.SingleExponential

open Formula Image GI.Faithful GI.Vector.Affine GI.RAM.Quartic
open Mixed.EvaluationRAM ChiefScan.Layers
open scoped Classical

attribute [local instance] Frame.FourthPower.spaceGroup Frame.FourthPower.spaceModule

attribute [local irreducible] Frame.Chief.letterCount

set_option maxHeartbeats 1100000


namespace Point

variable {d : ℕ} (z : Point d) [Nontrivial z.M.V] (r : z.Row) (g : (z.atom r).group)

abbrev Index := Fin (z.evalCell r g).D.ambient.length

def Agrees (j : z.Index r g) (T : z.Operator) : Prop :=
  ∃ A : z.LinearAt r, z.Induces r T A ∧ MixedMatrix.Correct (z.evalCell r g) j A

end Point

variable {α : Type} {Γ : Context α} {d : α → ℕ} {z : ∀ i, Point (d i)}
    [∀ i, Nontrivial (z i).M.V] (w : Shown Γ z)
    (r : ∀ i, (z i).Row) (hr : Num Γ (fun i => (r i).val))
    (g : ∀ i, ((z i).atom (r i)).group)

include w hr

theorem Shown.fromAmbient (T : ∀ i, (z i).Index (r i) (g i) → (z i).Operator)
    (ok : ∀ i j, (z i).Agrees (r i) (g i) j (T i j))
    (ht : Spectral.Table (Γ.bindFin fun i => ((z i).evalCell (r i) (g i)).D.ambient.length)
      (fun a => (z a.1).C.scalarBasis) (fun a => (z a.1).M.fourthRows)
      (fun a => LinearMap.toMatrixAlgEquiv (z a.1).M.ambientFourthBasis (T a.1 a.2))) :
    Lifts Γ (fun i => (z i).evalCell (r i) (g i)) := by
  refine MixedMatrix.family (fun i => (z i).evalCell (r i) (g i))
    (fun i j => (z i).Induces (r i) (T i j)) ok ?_
  intro A hA
  let m := fun i => ((z i).evalCell (r i) (g i)).D.ambient.length
  have q : Shown (Γ.bindFin m) (fun a => z a.1) := w.pull Sigma.fst some (fun _ _ => rfl)
  exact q.matrices (fun a => r a.1) (hr.liftFin m) (fun a => g a.1)
    (fun a => T a.1 a.2) ht (fun a => A a.1 a.2) (fun a => hA a.1 a.2)

end GI.RAM.First.Quartic.Inflation.Affine.Terminal.SingleExponential

end
