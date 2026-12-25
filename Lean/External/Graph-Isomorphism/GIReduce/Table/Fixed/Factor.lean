module

public import GITheory.Table.Fixed.Series
public import GITheory.Group.Maps.Derived
public import GIReduce.Table.Fixed.Advance

@[expose] public section

/-!
# Reading and testing a lifted chief step

Both endpoints are supplied by compressed generators in H. The order of
the section is computed from two stabilizer chains. Its abelian test
checks the upper generator commutators for membership in the lower group.
Neither operation requires a supplied factor order or a classification.
-/

namespace GI.Tables.Fixed

open GI.Faithful GI.ChiefStep

variable {G H : Type} [Group G] [Group H] {s d : ℕ}
    {R : Numbered d s G} (S : Scope R H)

namespace Scope

def order (z : List H) :=
  let ρ := RightAction.ofPerm S.base.action
  Sift.order (Sift.tentative ρ (List.finRange s) (Sift.strongList ρ (List.finRange s) z))

theorem order_exact (z : List H) : S.order z = Nat.card (listGroup z) := by
  let ρ := RightAction.ofPerm S.base.action
  have hf : Function.Injective ρ.toPerm := by
    rw [show ρ = _ from rfl, RightAction.toPerm_ofPerm]
    exact S.base.injective
  exact (Sift.strongList_correct ρ
    (Sift.isBase_of_faithful ρ hf (List.finRange s) List.mem_finRange (listGroup z))).2.2.order_eq

include S

theorem finite : Finite H := Finite.of_injective S.base.action S.base.injective

theorem size : Nat.card H ≤ 2 ^ (s ^ 2) := by
  have h := card_le_degree_pow (RightAction.ofPerm S.base.action)
    (by rw [RightAction.toPerm_ofPerm]; exact S.base.injective)
  rwa [Nat.card_fin, ← Nat.pow_two] at h

end Scope

structure Factor (s : ℕ) (B U : Subgroup H) [B.Normal] [U.Normal] where
  lower : List H
  upper : List H
  low : listGroup lower = B
  high : listGroup upper = U
  lower_length : lower.length ≤ s ^ 2
  upper_length : upper.length ≤ s ^ 2
  chief : ChiefStep B U

namespace Factor

variable {B U : Subgroup H} [B.Normal] [U.Normal] (A : Factor s B U)

abbrev membership : DecidablePred (· ∈ B) :=
  fun g => decidable_of_iff (Fibers.member S.base A.lower g = true)
    ((Fibers.member_spec S.base A.lower g).trans (by rw [A.low]))

def order := S.order A.upper / S.order A.lower

theorem order_exact : A.order S = Nat.card (sectionGroup B U) := by
  have := S.finite
  have hc := A.chief.card_layer ⊤
  rw [top_inf_eq, top_inf_eq] at hc
  rw [order, S.order_exact, S.order_exact, A.high, A.low, ← hc,
    Nat.mul_div_cancel_left _ Nat.card_pos]

def test := (NormalList.commutators A.upper A.upper).all (Fibers.member S.base A.lower)

theorem test_iff : A.test S ↔ IsMulCommutative (sectionGroup B U) := by
  have hU : (listGroup A.upper).Normal := A.high.symm ▸ (inferInstance : U.Normal)
  have hgen := NormalList.commutators_generate A.upper A.upper
  rw [A.high] at hgen
  have h : A.test S ↔ ⁅U, U⁆ ≤ B := by
    rw [test, List.all_eq_true, ← hgen]
    simp only [Fibers.member_spec S.base A.lower, A.low]
    exact ⟨fun he => Subgroup.normalClosure_le_normal (fun _ h => he _ h),
      fun he _ h => he (Subgroup.subset_normalClosure h)⟩
  have he := Subgroup.map_eq_bot_iff (f := QuotientGroup.mk' B) ⁅U, U⁆
  rw [QuotientGroup.ker_mk' B] at he
  rw [h, ← he, Subgroup.map_commutator,
    Subgroup.commutator_eq_bot_iff_le_centralizer]
  change sectionGroup B U ≤ Subgroup.centralizer (sectionGroup B U : Set (H ⧸ B)) ↔ _
  rw [isMulCommutative_iff]
  constructor
  · intro he a b
    exact Subtype.ext (Subgroup.mem_centralizer_iff.mp (he b.property) a.val a.property)
  · intro he g hg
    exact Subgroup.mem_centralizer_iff.mpr fun x hx =>
      congrArg Subtype.val (he ⟨x,hx⟩ ⟨g,hg⟩)

abbrev decideAbelian : Decidable (IsMulCommutative (sectionGroup B U)) :=
  decidable_of_iff _ (A.test_iff S)

def lifts : Transversal B U :=
  letI := S.finite
  letI := A.membership S
  Transversal.build A.upper A.high (A.order S) (A.order_exact S).ge

theorem count : (A.lifts S).reps.length = Nat.card (sectionGroup B U) := (A.lifts S).length

end Factor

end GI.Tables.Fixed
