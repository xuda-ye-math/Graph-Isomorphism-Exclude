module

public import GIReduce.Bound.Ordinary.TopPrincipal.Decompose.Native
public import GIReduce.Bound.Ordinary.TopPrincipal.Decompose.Decomposition
public import GIReduce.Bound.Ordinary.TopPrincipal.Chief.Terminal

@[expose] public section

/-!
# The native projective tensor decomposition

Include every step of the chief series. The tensor dimensions multiply
to the original dimension over the full commutant.
-/

noncomputable section

namespace GI.Vector.Affine.Frame.Chief

open Module GI.FiniteAlgebra GI.Vector.Coordinates.Decompose
open scoped TensorProduct

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d} (C : N.Chief)

def nativeSystem : System N.powerBase.representation 1
    (fun i : Fin C.n => Fin (C.nativeDim i) → N.powerBase.K) :=
  chainSystem C.native C.nativeMap C.native_range N.powerBase.representation
    C.native_injective C.native_mono C.first_native C.last_native C.native_join C.native_normalizes

theorem native_product :
    finrank N.powerBase.K N.V = ∏ i, C.nativeDim i := by
  have := C.nontrivial
  simpa only [finrank_pi,Fintype.card_fin] using C.nativeSystem.dimensions

def nativeDecomposition : GI.Vector.Coordinates.Decomposition N.powerBase.representation :=
  have := C.nontrivial
  C.nativeSystem.decomposition

theorem native_product_weight :
    ∏ i, C.nativeDim i = N.action.weight := by
  rw [← C.native_product]
  exact N.powerBase_dimension (N.commutant_field C.simple C.positive)

def nativeMotion (i : Fin C.n) :
    ProjectiveRight N.powerBase.K N.G (Fin (C.nativeDim i) → N.powerBase.K) where
  act g := C.nativeSystem.lift g i
  act_mul g h := by
    obtain ⟨c,hc⟩ := C.nativeSystem.motion.mul g h i
    refine ⟨c,fun x => ?_⟩
    let v := Function.update (0 : ∀ j, Fin (C.nativeDim j) → N.powerBase.K) i x
    have he : v i = x := by simp only [v,Function.update_self]
    change C.nativeSystem.lift (g*h) i x =
      (c : N.powerBase.K) • C.nativeSystem.lift h i (C.nativeSystem.lift g i x)
    rw [← he]
    exact hc v

theorem native_realizes (g : N.G) (i : Fin C.n)
    (A : End N.powerBase.K (Fin (C.nativeDim i) → N.powerBase.K)) :
    C.nativeMap i (LinearEquiv.conjAlgEquiv N.powerBase.K ((C.nativeMotion i).act g) A) =
      N.powerBase.representation.onEnd.act g (C.nativeMap i A) :=
  C.nativeSystem.realizes g i A

end GI.Vector.Affine.Frame.Chief
