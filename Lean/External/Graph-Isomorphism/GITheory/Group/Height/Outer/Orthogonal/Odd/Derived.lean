module

public import GITheory.Group.Height.Outer.Orthogonal.Odd.Generation
public import GITheory.Group.Height.Outer.PSp.Recognize.Conjugate
public import Mathlib.GroupTheory.IsPerfect

@[expose] public section

/-!
# Perfectness from a large isotropic subspace

For a fixed coefficient all nonzero directions give conjugate
transvections. On an isotropic summand with more than four elements we
can choose three directions whose seven nonempty subsums are nonzero.
Additivity of the mixed shear then kills the common image in every
abelian quotient. This also works over the field of two elements.
-/

namespace GI.Height.OuterBudget.Quad.OddSpace

open GI.Symplectic GI.Height.OuterBudget.Symp.Recognize

variable {F E A : Type*} [Field F] [Field E] [Algebra F E] [CommGroup A]
  {ℓ : E →ₗ[F] F} (q : Sp ℓ →* A)

theorem direction {x y : E × E} (hx : x ≠ 0) (hy : y ≠ 0) (c : F) :
    q (scaled ℓ x c) = q (scaled ℓ y c) := by
  obtain ⟨g,hg⟩ := move_nonzero ℓ hx hy
  apply isConj_iff_eq.mp
  apply q.map_isConj
  exact isConj_iff.mpr ⟨g,by rw [scaled_conjugate,hg]⟩

theorem mixed_sum (ℓ : E →ₗ[F] F) (c : F) (a b d : E) :
    mixed ℓ (a,0) (b+d,0) c = mixed ℓ (a,0) (b,0) c * mixed ℓ (a,0) (d,0) c := by
  have hp (u v : E) : pair ℓ (u,0) (v,0) = 0 := by simp [pair]
  have he : (b+d,(0:E)) = (b,0) + (d,0) := by simp
  apply Symplectic.ext
  intro x
  rw [Symplectic.mul_apply,mixed_apply (hp a (b+d)),mixed_apply (hp a b),mixed_apply (hp a d),he]
  simp only [pair_add,pair_smul,hp,add_pair,mul_zero,add_zero]
  module

theorem mixed_image (c : F) {b : E} (hb : b ≠ 0) (hab : 1 + b ≠ 0) :
    q (mixed ℓ (1,0) (b,0) c) = (q (scaled ℓ (1,0) c))⁻¹ := by
  have hb' : (b,(0:E)) ≠ 0 := by simp [hb]
  have hab' : (1,(0:E)) + (b,0) ≠ 0 := by simp [Prod.mk_add_mk,hab]
  have ho : ((1,0) : E × E) ≠ 0 := by simp
  rw [mixed,← scaled_inv,← scaled_inv,map_mul,map_mul,map_inv,map_inv,
    direction q hab' ho,direction q hb' ho,mul_inv_cancel_left]

theorem avoid_two [Finite E] (h : 2 < Nat.card E) : ∃ b : E, b ≠ 0 ∧ 1 + b ≠ 0 := by
  have hs : ¬ (Set.univ : Set E) ⊆ {0,-1} := by
    intro he
    have ht := (Set.ncard_le_ncard he).trans (Set.ncard_insert_le _ _)
    rw [Set.ncard_univ,Set.ncard_singleton] at ht
    omega
  obtain ⟨b,_,hb⟩ := Set.not_subset.mp hs
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff,not_or] at hb
  exact ⟨b,hb.1,fun he => hb.2 (neg_eq_of_add_eq_zero_right he).symm⟩

theorem avoid_four [Finite E] (h : 4 < Nat.card E) (b : E) :
    ∃ d : E, d ≠ 0 ∧ 1 + d ≠ 0 ∧ b + d ≠ 0 ∧ 1 + (b + d) ≠ 0 := by
  have hs : ¬ (Set.univ : Set E) ⊆ {0,-1,-b,-(1+b)} := by
    intro he
    have h₁ := (Set.ncard_le_ncard he).trans (Set.ncard_insert_le _ _)
    have h₂ := Set.ncard_insert_le (-1 : E) {-b,-(1+b)}
    have h₃ := Set.ncard_insert_le (-b) {-(1+b)}
    rw [Set.ncard_univ] at h₁
    rw [Set.ncard_singleton] at h₃
    omega
  obtain ⟨d,_,hd⟩ := Set.not_subset.mp hs
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff,not_or] at hd
  exact ⟨d,hd.1,fun he => hd.2.1 (neg_eq_of_add_eq_zero_right he).symm,
    fun he => hd.2.2.1 (neg_eq_of_add_eq_zero_right he).symm,
    fun he => hd.2.2.2 (neg_eq_of_add_eq_zero_right ((add_assoc _ _ _).trans he)).symm⟩

theorem large_image [Finite E] (h : 4 < Nat.card E) (c : F) :
    q (scaled ℓ (1,0) c) = 1 := by
  obtain ⟨b,hb,hb'⟩ := avoid_two (show 2 < Nat.card E by omega)
  obtain ⟨d,hd,hd',he,he'⟩ := avoid_four h b
  have hh := congrArg q (mixed_sum ℓ c 1 b d)
  rw [map_mul,mixed_image q c he he',mixed_image q c hb hb',mixed_image q c hd hd'] at hh
  exact inv_eq_one.mp (mul_left_cancel (hh.symm.trans (mul_one _).symm))

end GI.Height.OuterBudget.Quad.OddSpace
