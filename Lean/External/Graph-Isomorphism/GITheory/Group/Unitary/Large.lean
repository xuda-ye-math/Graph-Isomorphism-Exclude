module

public import GITheory.Group.Unitary.Matrix
public import GITheory.Group.Classical.Remaining

@[expose] public section

/-!
# Standard special unitary groups of dimension at least four

Write the dimension as four times the extension degree plus at most
three. The hyperbolic coordinates identify the full isometry group
and the determinant kernel contains its derived subgroup.
-/

namespace GI

theorem ClassicalGroup.central_comp {K G T : Type*} [Group K] [Group G] [Group T]
    (e : K ≃* G) (p : G →* T) (hp : p.ker ≤ Subgroup.center G) :
    (p.comp e.toMonoidHom).ker ≤ Subgroup.center K := by
  intro x hx
  apply Subgroup.mem_center_iff.mpr
  intro y
  apply e.injective
  rw [map_mul,map_mul]
  exact Subgroup.mem_center_iff.mp (hp (show e x ∈ p.ker from hx)) _

namespace Hermitian

open Matrix ClassicalGroup
universe u v
variable {F : Type v} [Field F] [StarRing F] [Finite F]
  {I : Type*} [Fintype I] [DecidableEq I]
  {T : Type u} [Group T] [Finite T] [Nontrivial T] {d : ℕ}

theorem large {z : F} (hz : star z ≠ z) (hn : 4 ≤ Nat.card I)
    (p : specialUnitaryGroup I F →* T) (hp : Function.Surjective p)
    (hk : p.ker ≤ Subgroup.center (specialUnitaryGroup I F)) (hd : EmbedsSym d T) :
    Nat.card T ≤ d ^ 128 ∨ Simple.PairedLinear.{u,v} T 4 := by
  let k := Nat.card I / 4
  let t := Nat.card I % 4
  have hn' : Nat.card I = 4*k + t := by unfold k t; omega
  have ht : t ≤ 3 := by unfold t; omega
  let _ : NeZero k := ⟨by omega⟩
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
  have hb' : Nat.card Z ≤ (Nat.card F ^ k)^4 := by
    rw [show Nat.card Z = Nat.card F ^ t by rw [Nat.card_fun,Nat.card_fin],← pow_mul]
    exact Nat.pow_le_pow_right Nat.card_pos (by omega)
  have hle : ⁅G,G⁆ ≤ special e := hG.symm ▸ derived_le e
  exact hermitian_image starRingAut B hle (p.comp a.toMonoidHom)
    (hp.comp a.surjective) (central_comp a p hk) hb' hd

end Hermitian
end GI
