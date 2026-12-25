module

public import Isomorphism.First.Quartic.First.Linear.Jobs.Independent.Native
public import GIReduce.Vector.Homogeneous.Quartic.Terminal.Chief.Independent.Realize

@[expose] public section

/-!
# The ambient fourth matrix of an independent action

The selected prime-field matrix is bijective over the native field.
Its linear equivalence agrees with the selected matrix on every
vector. The same-field tensor construction therefore reads only the
already computed row, without introducing a scalar normalization.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Terminal

open Formula Image GI.Faithful GI.Vector.Affine GI.RAM.Quartic
open GI.Vector.Coordinates.Independent
open GI.Vector.Coordinates Spectral

attribute [local instance] Frame.FourthPower.spaceGroup Frame.FourthPower.spaceModule

variable {α : Type} {Γ : Context α} {d : α → ℕ} {z : ∀ i, Point (d i)}
    {w : ∀ i, Route (z i).C.activePerm}

theorem Shown.independentFourth (h : Shown Γ z)
    (w : ∀ i, Route (z i).C.activePerm) (route : RouteData Γ z w) :
    Spectral.Table Γ (fun i => (z i).C.scalarBasis) (fun i => (z i).M.fourthRows)
      (fun i => LinearMap.toMatrixAlgEquiv (z i).M.ambientFourthBasis
        (fourth (z i).M.powerBase.K (((z i).C.independentMatrix_solves (w i)).equiv
          ((z i).C.independentMatrix_nonzero (w i)))).toLinearMap) := by
  let e := fun i => ((z i).C.independentMatrix_solves (w i)).equiv
    ((z i).C.independentMatrix_nonzero (w i))
  exact h.fourthEquiv e (h.independentMatrix w route)

end GI.RAM.First.Quartic.Inflation.Affine.Terminal
