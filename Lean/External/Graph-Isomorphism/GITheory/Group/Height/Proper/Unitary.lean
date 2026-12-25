module

public import GITheory.Group.Height.Proper.Paired
public import GITheory.Group.Unitary.Projective

@[expose] public section

/-!
# A small root or paired blocks for special unitary groups

A hyperbolic decomposition gives the large case. In dimensions two and
three use the action of SL₂ over the fixed field. If the fixed field has
at most three elements, count matrices directly.
-/

namespace GI.Hermitian

open Matrix ClassicalGroup Simple
universe u v
variable {F : Type v} [Field F] [StarRing F] [Finite F]
    {I : Type*} [Fintype I] [DecidableEq I] {T : Type u} [Group T]

theorem large_bound {z : F} (hz : star z ≠ z) (hn : 4 ≤ Nat.card I)
    (p : specialUnitaryGroup I F →* T) (hp : Function.Surjective p)
    (hk : p.ker ≤ Subgroup.center (specialUnitaryGroup I F)) :
    BoundedRoot.{u,v} T 128 ∨ PairedLinear.{u,v} T 4 := by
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
  exact (contains_unitary starRingAut B).derived_bound hle (p.comp a.toMonoidHom)
    (hp.comp a.surjective) (central_comp a p hk) hb'

theorem low_bound [Nontrivial T] {z : F} (hz : star z ≠ z) (hn : Nat.card I ≤ 3)
    (p : specialUnitaryGroup I F →* T) (hp : Function.Surjective p)
    (hk : p.ker ≤ Subgroup.center (specialUnitaryGroup I F)) :
    BoundedRoot.{u,v} T 128 := by
  have hh := (Nat.card_le_card_of_surjective _ hp).trans
    (Nat.card_le_card_of_injective (fun g : specialUnitaryGroup I F => g.val)
      Subtype.val_injective)
  rw [Matrix.card_matrix] at hh
  have ht : Nat.card T ≤ Nat.card (fixed F)^18 := by
    refine hh.trans ?_
    refine (Nat.pow_le_pow_left (fixed_bound hz) _).trans ?_
    rw [← pow_mul]
    have hi := Nat.mul_le_mul hn hn
    exact Nat.pow_le_pow_right Nat.card_pos (by omega)
  by_cases hf : 4 ≤ Nat.card (fixed F)
  · obtain ⟨f,hi⟩ := plane_action (I := I) hz (two_le p hp) hf
    exact BoundedRoot.of_field (LinearRoot.central f hi p hk)
      (ht.trans (Nat.pow_le_pow_right Nat.card_pos (by decide)))
  exact BoundedRoot.of_small (ht.trans ((Nat.pow_le_pow_left
    (show Nat.card (fixed F) ≤ 3 by omega) _).trans (by decide)))

end GI.Hermitian

namespace GI.Simple

universe u v
variable {T : Type u} [Group T] [Nontrivial T]

theorem ProjectiveUnitary.root_or_paired (h : ProjectiveUnitary.{u,v} T) :
    BoundedRoot.{u,v} T 128 ∨ PairedLinear.{u,v} T 4 := by
  obtain ⟨n,F,_,_,_,⟨z,hz⟩,⟨e⟩⟩ := h
  let p := QuotientGroup.mk' (Subgroup.center (Matrix.specialUnitaryGroup (Fin n) F))
  let q := e.toMonoidHom.comp p
  have hq := e.surjective.comp (QuotientGroup.mk'_surjective
    (Subgroup.center (Matrix.specialUnitaryGroup (Fin n) F)))
  have hk : q.ker ≤ Subgroup.center (Matrix.specialUnitaryGroup (Fin n) F) := by
    intro g hg
    exact (QuotientGroup.eq_one_iff g).mp
      (e.injective ((show e (p g) = 1 from hg).trans (map_one e).symm))
  by_cases hn : 4 ≤ Nat.card (Fin n)
  · exact Hermitian.large_bound hz hn q hq hk
  exact Or.inl (Hermitian.low_bound hz (by omega) q hq hk)

end GI.Simple
