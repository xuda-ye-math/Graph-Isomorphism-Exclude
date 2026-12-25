module

public import GITheory.Abelian.Heavy.Projection
public import GITheory.Group.Height.Subquotient
public import GITheory.Group.Abelian.Subdirect

@[expose] public section

/-!
# The first chief section above the degree

The upper endpoint of the section meets the centralizer of the lower
endpoint in a group mapping onto the whole section. If the image were
trivial, the induced action on the lower endpoint would be too large.
-/

namespace GI.Abelian.Heavy

open GI.Height Subgroup

variable {K : Type} [Group K] [Finite K] {D B : ℕ}
    {N M : Subgroup K} [N.Normal] [M.Normal]

omit [Finite K] in
theorem crossing {U : Subgroup K} (c : ChiefSeries K U) (hd : 0 < D)
    (big : D < Nat.card U) :
    ∃ N M : Subgroup K, ∃ _ : N.Normal, ∃ _ : M.Normal,
      ChiefStep N M ∧ Nat.card N ≤ D ∧ D < Nat.card M := by
  induction c with
  | bot => rw [Subgroup.card_bot] at big; omega
  | @step N M hN hM _ chief ih =>
    by_cases h : Nat.card N ≤ D
    · exact ⟨N,M,hN,hM,chief,h,big⟩
    · exact ih (by omega)

omit [M.Normal] in
theorem interval (h : N ≤ M) :
    mass M = mass N + mass (ChiefStep.sectionGroup N M) := by
  rw [mass.surjection _ ((QuotientGroup.mk' N).subgroupMap_surjective M),
    mass.congr (intervalKernel h)]

namespace Bounds

variable (h : Bounds K D B)
include h

theorem outside (chief : ChiefStep N M) (hn : Nat.card N ≤ D) (hm : D < Nat.card M) :
    mass K ≤ Nat.log 2 D + B + mass (ChiefStep.sectionGroup N M) := by
  have := (mass.le_log N).trans (Nat.log_mono_right hn)
  have := h.large M hm
  rw [mass.quotient M,interval chief.strict.le]
  omega

theorem nonabelian (big : B < mass (ChiefStep.sectionGroup N M)) :
    ¬ IsMulCommutative (ChiefStep.sectionGroup N M) := by
  intro ha
  let q := (QuotientGroup.mk' N).subgroupMap M
  have le : abelianOrder (ChiefStep.sectionGroup N M) ≤ abelianOrder M := by
    rw [abelianOrder.surjection q ((QuotientGroup.mk' N).subgroupMap_surjective M)]
    exact Nat.le_mul_of_pos_left _ (abelianOrder.pos _)
  rw [abelianOrder.of_solvable] at le
  have low := Nat.pow_lt_pow_right (by decide : 1 < 2) big
  exact low.not_ge ((mass.two_pow _).trans (le.trans ((abelianOrder.normal M).trans h.abelian)))

theorem onto (chief : ChiefStep N M) (hn : Nat.card N ≤ D)
    (big : B < mass (ChiefStep.sectionGroup N M)) :
    (M ⊓ centralizer (N : Set K)).map (QuotientGroup.mk' N) = ChiefStep.sectionGroup N M := by
  let C := centralizer (N : Set K)
  let q := QuotientGroup.mk' N
  have n := (inferInstance : (M ⊓ C).Normal).map q (QuotientGroup.mk'_surjective N)
  rcases chief.section_minimal.minimal _ n (map_mono inf_le_left) with zero | full
  · have le := (Subgroup.map_eq_bot_iff _).mp zero
    rw [show q.ker = N from QuotientGroup.ker_mk' N] at le
    let f := (QuotientGroup.mk' C).comp M.subtype
    let i := (M.subtype.comp f.ker.subtype).codRestrict N (fun x =>
      le ⟨x.val.property, (QuotientGroup.eq_one_iff x.val.val).mp x.property⟩)
    have hi : Function.Injective i :=
      fun _ _ he => Subtype.ext (Subtype.ext (congrArg (fun z : N => z.val) he))
    have := mass.injective i hi
    have := (mass.mono f.range).trans (h.small N hn)
    have := mass.kernel f
    have := interval chief.strict.le
    omega
  · exact full

end Bounds
end GI.Abelian.Heavy
