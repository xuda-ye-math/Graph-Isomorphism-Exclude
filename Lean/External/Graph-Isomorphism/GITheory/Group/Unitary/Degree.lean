module

public import GITheory.Group.Unitary.RankOne

@[expose] public section

/-!
# Field size in degree two and higher

A nontrivial central quotient sees the rank-one action over the
fixed field. This bounds the order of the full coefficient field by
the fourth power of the permutation degree.
-/

namespace GI.Hermitian

open Matrix ClassicalGroup
open scoped MatrixGroups
variable {F I T : Type*} [Field F] [StarRing F] [Finite F] [Fintype I] [DecidableEq I]
  [Group T] [Finite T] [Nontrivial T] {d : ℕ}

theorem plane_action {z : F} (hz : star z ≠ z) (hn : 2 ≤ Nat.card I)
    (hf : 4 ≤ Nat.card (fixed F)) :
    ∃ f : SL(2,fixed F) →* specialUnitaryGroup I F, Function.Injective f := by
  let t := Nat.card I - 2
  let Z := Fin t → F
  let w : I ≃ Unit ⊕ Unit ⊕ Fin t := Fintype.equivOfCardEq (by
    simp only [Fintype.card_sum,Fintype.card_unit,Fintype.card_fin]
    rw [← Nat.card_eq_fintype_card]
    unfold t
    omega)
  obtain ⟨α,ha⟩ := norm_neg_one hz
  obtain ⟨β,hb⟩ := trace_one hz
  obtain ⟨a,h₀,hs⟩ := skew hz
  let δ := Units.mk0 a h₀
  let e := (reshape (Z := Z) δ).trans (coordinates ha β w)
  let f := action (F := F) Z
  have hr : f.range ≤ isometryGroup e := by
    rintro _ ⟨g,rfl⟩ x y
    change pairing starRingAut (coordinates ha β w (reshape δ (f g x)))
      (coordinates ha β w (reshape δ (f g y))) =
      pairing starRingAut (coordinates ha β w (reshape δ x))
        (coordinates ha β w (reshape δ y))
    rw [standard ha hb,standard ha hb]
    exact reshape_preserve δ hs _ g x y
  have hp := LinearRoot.perfect (ι := Fin 2) (Or.inr hf)
  have he : ⁅f.range,f.range⁆ = f.range := by
    rw [← Subgroup.map_top,← Subgroup.map_commutator]
    exact congrArg (fun H => H.map f) hp.commutator_eq_top
  have hl : f.range ≤ special e :=
    he.ge.trans ((Subgroup.commutator_mono hr hr).trans (derived_le e))
  let q := f.codRestrict (special e) (fun g => hl ⟨g,rfl⟩)
  exact ⟨(matrixEquiv e).toMonoidHom.comp q,(matrixEquiv e).injective.comp
    (fun _ _ h => action_injective (congrArg Subtype.val h))⟩

theorem degree {z : F} (hz : star z ≠ z) (hn : 2 ≤ Nat.card I)
    (p : specialUnitaryGroup I F →* T) (hk : p.ker ≤ Subgroup.center (specialUnitaryGroup I F))
    (hd : EmbedsSym d T) : Nat.card F ≤ d^4 := by
  have h₀ := hd.two_le
  have h : Nat.card (fixed F) ≤ 2*d := by
    by_cases hf : 4 ≤ Nat.card (fixed F)
    · obtain ⟨f,hi⟩ := plane_action (I := I) hz hn hf
      exact hd.field_size (LinearRoot.central f hi p hk) (by decide)
    · omega
  have h₂ : 2*d ≤ d^2 := by rw [pow_two]; exact Nat.mul_le_mul_right _ h₀
  exact (fixed_bound hz).trans ((Nat.pow_le_pow_left (h.trans h₂) 2).trans_eq
    (by rw [← pow_mul]))

end GI.Hermitian
