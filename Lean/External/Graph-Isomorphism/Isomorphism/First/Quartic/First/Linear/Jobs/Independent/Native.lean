module

public import Isomorphism.First.Quartic.First.Linear.Jobs.Independent.Pairs
public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Terminal.Order.Diagonal.Power

@[expose] public section

/-!
# Fourth tensor powers from a measured prime-field matrix

A native-linear map is read by evaluating it on the native basis in
prime-field coordinates. The resulting coefficient table is tensorized
twice. Its index is an ordered pair of ordered pairs, exactly the one
used by the fourth-power basis of the original space.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Terminal

open Formula Image GI.Faithful GI.Vector.Affine GI.RAM.Quartic
open GI.Vector.Coordinates.Independent
open GI.Vector.Coordinates Spectral

attribute [local instance] Frame.FourthPower.spaceGroup Frame.FourthPower.spaceModule

variable {α : Type} {Γ : Context α} {d : α → ℕ} {z : ∀ i, Point (d i)}
    {w : ∀ i, Route (z i).C.activePerm}

namespace Shown

variable (h : Shown Γ z)
include h

theorem nativeOperator (T : ∀ i, Module.End (z i).M.powerBase.K (z i).M.V)
    (ht : Word Γ (fun i => Elimination.row (z i).M.coords.endomorphisms.tests
      ((T i).restrictScalars (ZMod (z i).p)))) :
    Spectral.Table Γ (fun i => (z i).C.scalarBasis) (fun i => (z i).M.ambientRows)
      (fun i => LinearMap.toMatrixAlgEquiv (z i).M.ambientBasis (T i)) := by
  let C := fun i => (z i).C
  apply Spectral.Table.make (h.data.scalarBasis C) (h.data.ambientLength C)
  intro β Δ e inc r s hr hs
  have k := h.data.pull (Δ := Δ) e inc.port inc.value
  exact (k.nativeChart (fun j => C (e j))).matrix_entry k.basis
    (T := fun j => T (e j)) (ht.weaken inc) (r := r) (s := s) (At.fin hr) (At.fin hs)

theorem fourthOperator (T : ∀ i, Module.End (z i).M.powerBase.K (z i).M.V)
    (ht : Word Γ (fun i => Elimination.row (z i).M.coords.endomorphisms.tests
      ((T i).restrictScalars (ZMod (z i).p)))) :
    Spectral.Table Γ (fun i => (z i).C.scalarBasis) (fun i => (z i).M.fourthRows)
      (fun i => LinearMap.toMatrixAlgEquiv (z i).M.ambientFourthBasis
        (Frame.FourthPower.fourOp (T i))) := by
  have b := h.data.scalarBasis (fun i => (z i).C)
  have n := h.data.ambientLength (fun i => (z i).C)
  have t := h.nativeOperator T ht
  have q := Spectral.Table.tensor b n n t t
  apply Word.congr (Spectral.Table.tensor b (productLength n n) (productLength n n) q q)
  intro i
  exact congrArg (Spectral.encode (z i).C.scalarBasis (z i).M.fourthRows)
    (Frame.Chief.four_matrix (z i).M.ambientBasis (T i))

theorem fourthEquiv (e : ∀ i, (z i).M.V ≃ₗ[(z i).M.powerBase.K] (z i).M.V)
    (ht : Word Γ (fun i => Elimination.row (z i).M.coords.endomorphisms.tests
      ((e i).toLinearMap.restrictScalars (ZMod (z i).p)))) :
    Spectral.Table Γ (fun i => (z i).C.scalarBasis) (fun i => (z i).M.fourthRows)
      (fun i => LinearMap.toMatrixAlgEquiv (z i).M.ambientFourthBasis
        (fourth (z i).M.powerBase.K (e i)).toLinearMap) :=
  h.fourthOperator (fun i => (e i).toLinearMap) ht

end Shown

end GI.RAM.First.Quartic.Inflation.Affine.Terminal
