module

public import GITheory.LogSquared.Models.Catalogue
public import GITheory.LogSquared.Models.Paired

@[expose] public section

/-!
# Hermitian coordinates retain the natural field and dimension
-/

namespace GI.LogSquared.Models
open Matrix GI.ClassicalGroup
open scoped MatrixGroups

variable {T F : Type} [Group T] [Field F]

open GI.Hermitian

variable [Finite T] [Nontrivial T]

theorem unitary_sizes [StarRing F] [Finite F] {I : Type} [Fintype I] [DecidableEq I]
    {z : F} (hz : star z ≠ z) (hm : 20 ≤ Nat.card I)
    (p : specialUnitaryGroup I F →* T)
    (hk : p.ker ≤ Subgroup.center (specialUnitaryGroup I F)) : Sizes T F (Nat.card I) := by
  let k := Nat.card I / 4
  let t := Nat.card I % 4
  have hn : Nat.card I = 4*k + t := by unfold k t; omega
  have ht : t ≤ 3 := by unfold t; omega
  have : NeZero k := ⟨by omega⟩
  let Z := Fin t → F
  let w : I ≃ Pair k ⊕ Pair k ⊕ Fin t := Fintype.equivOfCardEq (by
    simp only [Pair,Nat.card_sum,Nat.card_fin,← Nat.card_eq_fintype_card]
    omega)
  obtain ⟨α,ha⟩ := norm_neg_one hz
  obtain ⟨β,hb⟩ := trace_one hz
  let e := coordinates ha β w
  let B : Z → Z → F := pairing starRingAut
  let G := ClassicalGroup.unitary starRingAut (Pair k) B
  have hG : G = isometryGroup e := by
    have he : (fun x y => pairing starRingAut (e x) (e y)) =
        hermitian (ι := Pair k) starRingAut B :=
      funext fun x => funext fun y => standard ha hb w x y
    exact congrArg isometries he.symm
  let a := matrixEquiv e
  have hle : ⁅G,G⁆ ≤ special e := hG.symm ▸ derived_le e
  exact from_derived hm (by omega : Nat.card I ≤ 8*k)
    (contains_unitary starRingAut B) hle (p.comp a.toMonoidHom) (central_comp a p hk)

theorem unitary_case (h : Simple.ProjectiveUnitary.{0,0} T) : Cheap T ∨ Large T := by
  obtain ⟨n,F,_,_,_,⟨z,hz⟩,⟨e⟩⟩ := h
  obtain ⟨p,hp,hk⟩ := quotient e
  by_cases hm : 20 ≤ Nat.card (Fin n)
  · have hs := unitary_sizes hz hm p hk.le
    rw [Nat.card_fin] at hs
    exact .inr (.unitary ⟨z,hz⟩ e hs)
  left
  have ho := (Nat.card_le_card_of_surjective _ hp).trans
    (Nat.card_le_card_of_injective (fun g : specialUnitaryGroup (Fin n) F => g.val)
      Subtype.val_injective)
  rw [Matrix.card_matrix] at ho
  apply bounded (lt_of_not_ge hm) ho
  intro d hd
  exact Hermitian.degree hz (Hermitian.two_le p hp) p hk.le hd

end GI.LogSquared.Models

