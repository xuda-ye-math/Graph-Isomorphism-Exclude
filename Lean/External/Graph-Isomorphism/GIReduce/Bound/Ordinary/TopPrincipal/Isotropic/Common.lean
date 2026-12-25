module

public import GIReduce.Bound.Ordinary.TopPrincipal.Isotropic.Native
public import GIReduce.Bound.Ordinary.TopPrincipal.Decompose.ChangeLift
public import Mathlib.FieldTheory.Finite.Extension

@[expose] public section

/-!
# One working field for all elementary slots

Choose an extension of degree equal to the product of the native
dimensions. Every active elementary slot and every inactive slot has
a permuted basis of fourth-power lines in the resulting system.
-/

noncomputable section

namespace GI.Vector.Affine.Frame.Chief

open GI.Vector.Coordinates GI.FiniteAlgebra GI.ChiefStep Module
open scoped TensorProduct

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d} (C : N.Chief)
    (E : Type) [Field E] [Algebra N.powerBase.K E]

def changedMotion (i : Fin C.n) : ProjectiveRight E N.G (Fin (C.nativeDim i) → E) := by
  have := C.nontrivial
  let S := C.nativeSystem.change E
  refine ⟨fun g => S.lift g i, fun g h => ?_⟩
  obtain ⟨c,hc⟩ := S.motion.mul g h i
  refine ⟨c,fun x => ?_⟩
  let v := Function.update (0 : ∀ j, Fin (C.nativeDim j) → E) i x
  have hv : v i = x := Function.update_self ..
  rw [← hv]
  exact hc v

theorem changedMotion_lift (i : Fin C.n) (g : N.G) :
    ∃ a : Eˣ, ∀ v, (C.changedMotion E i).act g (Isotropic.e N.powerBase.K E (C.nativeDim i) v) =
      (a : E) • Isotropic.e N.powerBase.K E (C.nativeDim i)
        (((C.nativeMotion i).act g).baseChange N.powerBase.K E _ _ v) := by
  have := C.nontrivial
  exact C.nativeSystem.change_lift E g i

theorem common_lines [Finite E] (hd : N.action.weight ∣ finrank N.powerBase.K E)
    (i : Fin C.n)
    (ha : 2 ≤ C.nativeDim i → IsMulCommutative (sectionGroup (C.lower i).group (C.upper i).group)) :
    Nonempty (LineBasis (projectiveFour (C.changedMotion E i))) :=
  C.native_lines i ha E hd _ (C.changedMotion_lift E i)

theorem common_field :
    ∃ (F : Type) (_ : Field F) (_ : Finite F) (_ : Algebra N.powerBase.K F),
      finrank N.powerBase.K F = N.action.weight ∧
      Nat.card F = Nat.card N.powerBase.K ^ N.action.weight ∧
      ∀ i : Fin C.n,
        (2 ≤ C.nativeDim i → IsMulCommutative (sectionGroup (C.lower i).group (C.upper i).group)) →
        Nonempty (LineBasis (projectiveFour (C.changedMotion F i))) := by
  have := C.nontrivial
  obtain ⟨q,hq⟩ := CharP.exists N.powerBase.K
  let _ : Fact q.Prime := ⟨CharP.char_is_prime N.powerBase.K q⟩
  let _ : NeZero N.action.weight :=
    ⟨(N.action.weight_pos (N.commutant_field C.simple C.positive)).ne'⟩
  let F := FiniteField.Extension N.powerBase.K q N.action.weight
  have hd : finrank N.powerBase.K F = N.action.weight :=
    FiniteField.finrank_extension N.powerBase.K q N.action.weight
  exact ⟨F,inferInstance,inferInstance,inferInstance,hd,
    FiniteField.natCard_extension N.powerBase.K q N.action.weight, C.common_lines F (by rw [hd])⟩

end GI.Vector.Affine.Frame.Chief
