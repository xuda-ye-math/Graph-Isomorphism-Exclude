module

public import GIReduce.Bound.Ordinary.TopPrincipal.Isotropic.Arbitrary
public import GIReduce.Bound.Ordinary.TopPrincipal.Isotropic.Native

@[expose] public section

/-!
# Native lines at each abelian chief slot

An inactive one-dimensional slot has a line without any hypothesis
on its chief section. At every active abelian slot the original
projective action suffices, as does any scalar extension.
-/

noncomputable section

namespace GI.Vector.Affine.Frame.Chief

open GI.Vector.Coordinates GI.FiniteAlgebra GI.ChiefStep Module

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d} (C : N.Chief)

theorem intrinsic_lines (i : Fin C.n)
    (ha : 2 ≤ C.nativeDim i → IsMulCommutative (sectionGroup (C.lower i).group (C.upper i).group)) :
    Nonempty (LineBasis (projectiveFour (C.nativeMotion i))) := by
  by_cases hi : 2 ≤ C.nativeDim i
  · rw [← C.nativeAction_motion i hi]
    exact Isotropic.isotropic_plane_native (C.nativeAction i hi) (C.step i) (ha hi)
  apply Isotropic.one_lines
  rw [finrank_pi,Fintype.card_fin]
  have := C.native_nonzero i
  omega

theorem native_lines_over (i : Fin C.n)
    (ha : 2 ≤ C.nativeDim i → IsMulCommutative (sectionGroup (C.lower i).group (C.upper i).group))
    (E : Type) [Field E] [Finite E] [Algebra N.powerBase.K E]
    (σ' : ProjectiveRight E N.G (Fin (C.nativeDim i) → E))
    (he : ∀ g, ∃ a : Eˣ, ∀ v, σ'.act g (Isotropic.e N.powerBase.K E (C.nativeDim i) v) =
      (a : E) • Isotropic.e N.powerBase.K E (C.nativeDim i)
        (((C.nativeMotion i).act g).baseChange N.powerBase.K E _ _ v)) :
    Nonempty (LineBasis (projectiveFour σ')) := by
  by_cases hi : 2 ≤ C.nativeDim i
  · refine Isotropic.isotropic_plane_over (C.nativeAction i hi) (C.step i) (ha hi) σ'
      (Isotropic.e N.powerBase.K E (C.nativeDim i)) ?_
    rw [C.nativeAction_motion]
    exact he
  apply Isotropic.one_lines
  rw [finrank_pi,Fintype.card_fin]
  have := C.native_nonzero i
  omega

end GI.Vector.Affine.Frame.Chief

