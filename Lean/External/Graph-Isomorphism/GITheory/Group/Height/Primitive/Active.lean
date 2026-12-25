module

public import GITheory.Group.Simple.Alternating.Support
public import GITheory.Bound.Cost.Scale

@[expose] public section

/-!
# A power gap after the natural alternating action

Two active letters suffice to cover all ordered pairs by one translate
of the active set for each coset in the full symmetric group.
-/

namespace GI.Height.Primitive

open Equiv GI.Simple.Support

variable {X : Type} [Fintype X] [DecidableEq X] (U : Subgroup (alternatingGroup X))

private theorem many_active [DecidablePred (· ∈ U)]
    (hx : 5 ≤ Nat.card X) (h : Nat.card X < U.index) : 1 < (active U).card := by
  have : Nontrivial X := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  by_contra! hl
  obtain ⟨x,hh⟩ : ∃ x, ∀ y ∈ active U, y = x := by
    by_cases ha : (active U).Nonempty
    · obtain ⟨a,ha⟩ := ha
      exact ⟨a,fun y hy => Finset.card_le_one.mp hl y hy a ha⟩
    · exact ⟨Classical.arbitrary X,fun y hy => False.elim (ha ⟨y,hy⟩)⟩
  have he : MulAction.stabilizer (alternatingGroup X) x ≤ U := by
    intro g hg
    apply fix_mem
    intro z hz
    rw [hh z hz]
    exact hg
  have hf := Nat.le_of_dvd (Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite)
    (Subgroup.index_dvd_of_le he)
  rw [MulAction.index_stabilizer] at hf
  exact h.not_ge (hf.trans (Set.ncard_le_card _))

private theorem active_mem [DecidablePred (· ∈ U)] (g : Perm X)
    (hg : g ∈ U.map (alternatingGroup X).subtype) {x : X} (hx : x ∈ active U) :
    g x ∈ active U := by
  obtain ⟨y,hy,rfl⟩ := hg
  have he : U.map (MulAut.conjNormal y.val).toMonoidHom = U := by
    ext z
    constructor
    · rintro ⟨w,hw,rfl⟩
      exact U.mul_mem (U.mul_mem hy hw) (U.inv_mem hy)
    · intro hz
      refine ⟨y⁻¹ * z * y,U.mul_mem (U.mul_mem (U.inv_mem hy) hz) hy,?_⟩
      change y * (y⁻¹ * z * y) * y⁻¹ = z
      group
  rw [← equivariant U U y.val he]
  exact Finset.mem_map.mpr ⟨x,hx,rfl⟩

omit [Fintype X] in
private theorem pair_images {a b : X} (ha : a ≠ b) (x y : X) :
    ∃ g : Perm X, g a = x ∧ (g b = y ∨ g a = y) := by
  by_cases he : x = y
  · exact ⟨swap a x,swap_apply_left _ _,Or.inr ((swap_apply_left _ _).trans he)⟩
  refine ⟨swap (swap a x b) y * swap a x,?_,Or.inl (swap_apply_left _ _)⟩
  have hn : x ≠ swap a x b :=
    fun h => ha ((swap a x).injective ((swap_apply_left _ _).trans h))
  rw [Perm.mul_apply,swap_apply_left,swap_apply_of_ne_of_ne hn he]

theorem pairs [DecidablePred (· ∈ U)]
    (hx : 5 ≤ Nat.card X) (h : Nat.card X < U.index) :
    Nat.card X ^ 2 ≤ U.index * 2 * (active U).card ^ 2 := by
  have : Nontrivial X := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  let K := U.map (alternatingGroup X).subtype
  have hi : Nat.card (Perm X ⧸ K) = U.index * 2 := by
    rw [← Subgroup.index_eq_card]
    have he : (alternatingGroup X).index = 2 :=
      Nat.eq_of_mul_eq_mul_right Nat.card_pos
        ((alternatingGroup X).index_mul_card.trans two_mul_nat_card_alternatingGroup.symm)
    rw [show K = _ from rfl,Subgroup.index_map,Subgroup.ker_subtype,
      sup_bot_eq,Subgroup.subtype_range,he]
  obtain ⟨a,ha,b,hb,hn⟩ := Finset.one_lt_card.mp (many_active U hx h)
  let F : (Perm X ⧸ K) × ↥(active U) × ↥(active U) → X × X :=
    fun (i,c,d) => (i.out c,i.out d)
  have hs : Function.Surjective F := by
    rintro ⟨x,y⟩
    obtain ⟨g,hx',hy'⟩ := pair_images hn x y
    let i := QuotientGroup.mk (s := K) g
    have hg : i.out⁻¹ * g ∈ K := QuotientGroup.eq.mp (Quotient.out_eq i)
    let c : ↥(active U) := ⟨_,active_mem U _ hg ha⟩
    let d : ↥(active U) := ⟨_,active_mem U _ hg hb⟩
    have hc : i.out c.val = x := by simp [c,hx']
    rcases hy' with hh|hh
    · exact ⟨(i,c,d),Prod.ext hc (show i.out d.val = y by simp [d,hh])⟩
    · exact ⟨(i,c,c),Prod.ext hc (hc.trans (hx'.symm.trans hh))⟩
  have hl := Nat.card_le_card_of_surjective _ hs
  have he : Nat.card ↥(active U) = (active U).card := by
    rw [Nat.card_eq_fintype_card,Fintype.card_coe]
  simpa only [Nat.card_prod,hi,he,pow_two] using hl

theorem index_gap (hx : 5 ≤ Nat.card X) (h : Nat.card X < U.index) :
    Nat.card X ^ 4 ≤ 2 ^ 40 * U.index ^ 3 := by
  classical
  have hc := active_card U
  have hl := Binary.polynomial_le (Nat.clog 2 U.index) 4
  have hh := Binary.pow_clog_le (show 1 < U.index by omega)
  calc
    _ = (Nat.card X ^ 2)^2 := by ring
    _ ≤ (U.index * 2 * (active U).card ^ 2)^2 :=
      Nat.pow_le_pow_left (pairs U hx h) _
    _ = 4 * U.index ^ 2 * (active U).card ^ 4 := by ring
    _ ≤ 4 * U.index ^ 2 * (20 * (Nat.clog 2 U.index + 1))^4 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
    _ = 640000 * U.index ^ 2 * (Nat.clog 2 U.index + 1)^4 := by ring
    _ ≤ 640000 * U.index ^ 2 * (2^(4^2) * (2 * U.index)) :=
      Nat.mul_le_mul_left _ (hl.trans (Nat.mul_le_mul_left _ hh))
    _ = 83886080000 * U.index ^ 3 := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (by decide)

end GI.Height.Primitive


