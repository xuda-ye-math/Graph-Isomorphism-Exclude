module

public import GITheory.Group.Height.Outer.Geck.Weyl.Kernel

@[expose] public section

/-!
# Diagonal characters and the order of the kernel

The character on a root group is read from the inverse of the
opposite root entry. Its restriction to each simple torus is the
integer pairing with the corresponding simple coroot.
-/

noncomputable section
namespace GI.Geck.Bruhat

open RootPairing
open scoped Classical

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N] {P : RootPairing ι ℤ M N}
  [Fintype ι] [P.IsReduced] {b : P.Base} {K : Type*} [Field K]

def diagonalCharacter (b : P.Base) (K : Type*) [Field K] (i : ι) :
    diagonal b K →* Kˣ where
  toFun g := Units.mk0 _ (diagonal_nonzero g.property i)
  map_one' := by
    apply Units.ext
    change matrix (1 : Rep b K) (.inr i) (.inr i) = 1
    rw [matrix_one,Matrix.one_apply_eq]
  map_mul' g h := by
    apply Units.ext
    change matrix (g.val*h.val) (.inr i) (.inr i) =
      matrix g.val (.inr i) (.inr i) * matrix h.val (.inr i) (.inr i)
    rw [matrix_apply,mul_apply_eq_comp,diagonal_right g.property,← matrix_apply]

theorem diagonalCharacter_val (g : diagonal b K) (i : ι) :
    (diagonalCharacter b K i g).val = matrix g.val (.inr i) (.inr i) := rfl

theorem diagonalCharacter_torus (i : b.support) (c : Kˣ) (k : ι) :
    diagonalCharacter b K k ⟨torus i c,torus_mem_diagonal i c⟩ = c ^ P.pairing k i := by
  apply Units.ext
  rw [diagonalCharacter_val,Units.val_zpow_eq_zpow_val]
  simp [matrix_apply,torus_right]

def rootCharacter (b : P.Base) (K : Type*) [Field K] (j : ι) : diagonal b K →* Kˣ :=
  (diagonalCharacter b K (P.reflectionPerm j j))⁻¹

theorem rootCharacter_torus (i : b.support) (c : Kˣ) (j : ι) :
    rootCharacter b K j ⟨torus i c,torus_mem_diagonal i c⟩ = c ^ P.pairing j i := by
  rw [rootCharacter,MonoidHom.inv_apply,diagonalCharacter_torus,
    P.pairing_reflectionPerm_self_left,zpow_neg,inv_inv]

theorem diagonal_injective (s : Coloring b) {g h : diagonal b K}
    (he : ∀ i, diagonalCharacter b K i g = diagonalCharacter b K i h) : g = h := by
  apply Subtype.ext
  apply LinearEquiv.ext
  intro x
  funext k
  cases k with
  | inl i => rw [diagonal_left s g.property,diagonal_left s h.property]
  | inr i =>
    rw [diagonal_right g.property,diagonal_right h.property,← diagonalCharacter_val,
      ← diagonalCharacter_val,he]

theorem rootCharacter_injective (s : Coloring b) {g h : diagonal b K}
    (he : ∀ i, rootCharacter b K i g = rootCharacter b K i h) : g = h := by
  apply diagonal_injective s
  intro i
  have h' := he (P.reflectionPerm i i)
  rw [rootCharacter,MonoidHom.inv_apply,MonoidHom.inv_apply,
    show P.reflectionPerm (P.reflectionPerm i i) (P.reflectionPerm i i) = i
      from P.indexNeg.neg_neg i] at h'
  exact inv_injective h'

theorem diagonal_card_dvd (s : Coloring b) (K : Type*) [Field K] [Finite K] :
    Nat.card (diagonal b K) ∣ (Nat.card K - 1) ^ Nat.card ι := by
  let f : diagonal b K →* (ι → Kˣ) := MonoidHom.pi (diagonalCharacter b K)
  have hi : Function.Injective f := fun _ _ he => diagonal_injective s (congrFun he)
  have h := Subgroup.card_dvd_of_injective f hi
  rwa [Nat.card_fun,Nat.card_units] at h

end GI.Geck.Bruhat
end
