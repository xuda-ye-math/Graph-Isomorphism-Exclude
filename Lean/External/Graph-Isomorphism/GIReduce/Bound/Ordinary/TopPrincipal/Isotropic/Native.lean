module

public import GIReduce.Bound.Ordinary.TopPrincipal.Isotropic.Section
public import GIReduce.Bound.Ordinary.TopPrincipal.ChiefSection.Native

@[expose] public section

/-!
# Common-field lines at every fixed slot

The product of all native dimensions is the weight. Each native
dimension therefore divides the chosen working degree whenever the
weight does. Inactive slots already have dimension one, independently
of the type of their section.
-/

noncomputable section

namespace GI.Vector.Affine.Frame.Chief

open GI.Vector.Coordinates GI.FiniteAlgebra GI.ChiefStep Module
open scoped TensorProduct

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d} (C : N.Chief)

theorem native_dvd_weight (i : Fin C.n) : C.nativeDim i ∣ N.action.weight := by
  rw [← C.native_product_weight]
  exact Finset.dvd_prod_of_mem C.nativeDim (Finset.mem_univ i)

theorem native_lines (i : Fin C.n)
    (ha : 2 ≤ C.nativeDim i → IsMulCommutative (sectionGroup (C.lower i).group (C.upper i).group))
    (E : Type) [Field E] [Finite E] [Algebra N.powerBase.K E]
    (hd : N.action.weight ∣ finrank N.powerBase.K E)
    (σ' : ProjectiveRight E N.G (Fin (C.nativeDim i) → E))
    (he : ∀ g, ∃ a : Eˣ, ∀ v, σ'.act g (Isotropic.e N.powerBase.K E (C.nativeDim i) v) =
      (a : E) • Isotropic.e N.powerBase.K E (C.nativeDim i)
        (((C.nativeMotion i).act g).baseChange N.powerBase.K E _ _ v)) :
    Nonempty (LineBasis (projectiveFour σ')) := by
  by_cases hi : 2 ≤ C.nativeDim i
  · refine Isotropic.isotropic_plane (C.nativeAction i hi) (C.step i) (ha hi) ?_ σ'
      (Isotropic.e N.powerBase.K E (C.nativeDim i)) ?_
    · rw [finrank_pi, Fintype.card_fin]
      exact (C.native_dvd_weight i).trans hd
    · rw [C.nativeAction_motion]
      exact he
  · apply Isotropic.one_lines
    rw [finrank_pi, Fintype.card_fin]
    have := C.native_nonzero i
    omega

end GI.Vector.Affine.Frame.Chief
