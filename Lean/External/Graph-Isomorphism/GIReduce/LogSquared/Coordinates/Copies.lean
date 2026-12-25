module

public import GIReduce.LogSquared.Coordinates.Rebase

@[expose] public section

/-!
# Compatibility through the chosen identifications of equivalent slots
-/

namespace GI.LogSquared.Coordinates
open GI.FiniteAlgebra GI.Vector.Coordinates Module Submodule
open GI.LogSquared.Classical GI.LogSquared.Classical.Natural GI.LogSquared.Classical.Twist.Data

variable {E V : Type} [Field E] [AddCommGroup V] [Module E V]

namespace LineTable
open TensorProduct

variable {W Z : Type} [AddCommGroup W] [Module E W] [AddCommGroup Z] [Module E Z]
    (i : W ≃ₗ[E] V) (k : Z ≃ₗ[E] V) (e : W ≃ₗ[E] Z)

theorem double_copy (d : V ≃ₗ[E] V) (c : E) (hc : ∀ x, k (e x) = c • d (i x))
    (z : W ⊗[E] W) :
    TensorProduct.congr k k (TensorProduct.congr e e z) =
      (c*c) • TensorProduct.congr d d (TensorProduct.congr i i z) := by
  induction z with
  | tmul x y =>
    rw [congr_tmul,congr_tmul,congr_tmul,congr_tmul,hc,hc,smul_tmul_smul]
  | add x y hx hy => rw [map_add,map_add,map_add,map_add,hx,hy,smul_add]

variable [FiniteDimensional E V] {J : Type} [Group J] {Q : ProjectiveRight E J V}
    {r : List (Fourth E (Dual E V))} (hr : FourthLines Q r) {w : List (Fourth E V)}
    (hw : Spans E w)

noncomputable def copy := (refined hr hw).along (fourth E i)

theorem copy_size :
    (copy i hr hw).forms.length ≤ (finrank E W)^(772+8*GI.CFSG.Scale.outerPower) := by
  rw [copy,along_length,i.finrank_eq]
  exact refined_size hr hw

theorem copy_compatible (j : J) (c : E) (hc : ∀ x, k (e x) = c • Q.act j (i x)) :
    (copy i hr hw).Compatible (copy k hr hw) (fourth E e) := by
  apply rebase _ _ _ _ (refined_move hr hw j) ((c*c)*(c*c))
  exact double_copy _ _ _ _ _ (double_copy i k e (Q.act j) c hc)

end LineTable

end GI.LogSquared.Coordinates

