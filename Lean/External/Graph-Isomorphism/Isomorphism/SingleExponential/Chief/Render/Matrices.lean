module

public import Isomorphism.SingleExponential.Chief.Render.Feed
public import Isomorphism.Enumeration.Chief.Columns.Measure

@[expose] public section

/-!
# Lifting ambient operators into the mixed cell

The basis columns and coefficients of each induced operator are those
of the installed quotient basis.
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

variable {d : ℕ} (z : Point d) [Nontrivial z.M.V] (r : z.Row)

abbrev Operator := Module.End z.M.powerBase.K z.M.Fourth
abbrev LinearAt := ((z.atom r).family.W (z.atom r).label) ≃ₗ[z.M.powerBase.K]
  ((z.atom r).family.W (z.atom r).label)

def Induces (T : z.Operator) (A : z.LinearAt r) : Prop :=
  ∀ y, (z.atom r).columns.q (T y) = A ((z.atom r).columns.q y)

end Point

variable {α : Type} {Γ : Context α} {d : α → ℕ} {z : ∀ i, Point (d i)}
    [∀ i, Nontrivial (z i).M.V] (w : Shown Γ z)
    (r : ∀ i, (z i).Row) (hr : Num Γ (fun i => (r i).val))
    (g : ∀ i, ((z i).atom (r i)).group)

include w hr

theorem Shown.matrices (T : ∀ i, (z i).Operator)
    (ht : Spectral.Table Γ (fun i => (z i).C.scalarBasis) (fun i => (z i).M.fourthRows)
      (fun i => LinearMap.toMatrixAlgEquiv (z i).M.ambientFourthBasis (T i)))
    (A : ∀ i, (z i).LinearAt (r i)) (hA : ∀ i, (z i).Induces (r i) (T i) (A i)) :
    Matrices Γ (fun i => (z i).evalCell (r i) (g i)) A := by
  obtain ⟨_,h⟩ := w.layers.jointColumnsAt w.degree w.scale
    (fun i => (z i).main) r hr
  let n := fun i => ((z i).atom (r i)).columns.size
  let m := fun a : Σ i, Fin (n i) => n a.1
  have e : Inclusion Γ ((Γ.bindFin n).bindFin m)
      (fun x => x.1.1) := ⟨fun k => some (some k),fun _ _ => rfl⟩
  exact (h.weaken e).matrices (fun x => T x.1.1) ((ht.liftFin n).liftFin m)
    (fun x => A x.1.1) (fun x => hA x.1.1)
    (a := Sigma.snd) (b := fun x => x.1.2) (Num.finIndex _ _) ((Num.finIndex Γ n).liftFin m)

end GI.RAM.First.Quartic.Inflation.Affine.Terminal.SingleExponential

end
