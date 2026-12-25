module

public import GITheory.Group.Geck.Coordinates

@[expose] public section

/-!
# Reducing the integral Geck operators to a field

For a long simple root a nonzero entry between two root vectors
has coefficient one. In the Cartan block the diagonal contributes
twice the distinguished coordinate. The other entries give the
linear form of the chart.
-/

noncomputable section
namespace GI.Geck

open RootPairing
variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N] {P : RootPairing ι ℤ M N}
  {b : P.Base} (i : b.support) (E : Type*) [Field E]
open Matrix
open scoped Classical

def cartan : Rest i E →ₗ[E] E where
  toFun z := ∑ j : b.support, if h : j = i then 0
    else (↑|b.cartanMatrix i j| : E) * z.1 ⟨j,h⟩
  map_add' x y := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : j = i <;> simp [hj,mul_add]
  map_smul' a x := by
    rw [RingHom.id_apply,Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : j = i <;> simp [hj,mul_left_comm]

variable {E}

theorem cartan_split (x : Index b → E) :
    (∑ j : b.support, (↑|b.cartanMatrix i j| : E) * x (.inl j)) =
    2 * x (.inl i) + cartan i E (read i x).2.1 := by
  have hh : 2 * x (.inl i) =
      ∑ j : b.support, if i = j then 2 * x (.inl j) else 0 :=
    (Fintype.sum_ite_eq i (fun j => 2 * x (.inl j))).symm
  rw [hh]
  simp only [cartan,LinearMap.coe_mk,AddHom.coe_mk,read]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : j = i
  · subst j; norm_num
  · simp [hj,Ne.symm hj]

variable [Fintype ι]
variable {i} (h : Long P i)
include h

theorem e_entry (k j : ι) : GeckConstruction.e i (.inr k) (.inr j) =
    if P.pairing k i = 1 ∧ j = P.reflectionPerm i k then 1 else 0 := by
  simp only [GeckConstruction.e,fromBlocks_apply₂₂,of_apply]
  split
  next he =>
    obtain ⟨hw,rfl⟩ := h.add.mp he
    rw [h.bot hw,reflect,hw,P.reflectionPerm_involutive]
    simp
  next he =>
    symm
    apply ite_eq_right_iff.mpr
    rintro ⟨hw,rfl⟩
    exfalso
    apply he
    apply h.add.mpr
    rw [reflect,hw,P.reflectionPerm_involutive]
    exact ⟨rfl,rfl⟩

theorem f_entry (k j : ι) : GeckConstruction.f i (.inr k) (.inr j) =
    if P.pairing k i = -1 ∧ j = P.reflectionPerm i k then 1 else 0 := by
  simp only [GeckConstruction.f,fromBlocks_apply₂₂,of_apply]
  split
  next he =>
    obtain ⟨hw,rfl⟩ := h.sub.mp he
    rw [h.top hw,reflect,hw,P.reflectionPerm_involutive]
    simp
  next he =>
    symm
    apply ite_eq_right_iff.mpr
    rintro ⟨hw,rfl⟩
    exfalso
    apply he
    apply h.sub.mpr
    rw [reflect,hw,P.reflectionPerm_involutive]
    exact ⟨by omega,rfl⟩

end GI.Geck
end
