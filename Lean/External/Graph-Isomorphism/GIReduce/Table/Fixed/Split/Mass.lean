module

public import GIReduce.Table.Fixed.Split.Derived
public import GIReduce.Table.Fixed.Split.Build
public import GITheory.Group.Affine.Regular

@[expose] public section

/-!
# Where the algorithm needs a fast normal split

During the descent to the first factor every abelian upper endpoint
acts regularly. During affine refinement an abelian subinterval
contributes its full order to the final product of abelian orders.
Thus a large abelian interval never needs a separate fast algorithm.
-/

namespace GI.Tables.Fixed

open GI.ChiefStep

variable {d k : ℕ} {x : ImageTask d k} (B M U : Node x)

namespace Node

theorem abelian_iff :
    IsMulCommutative (sectionGroup B.group U.group) ↔ ⁅U.group, U.group⁆ ≤ B.group := by
  have he := Subgroup.map_eq_bot_iff (f := QuotientGroup.mk' B.group) ⁅U.group, U.group⁆
  rw [QuotientGroup.ker_mk' B.group, Subgroup.map_commutator,
    Subgroup.commutator_eq_bot_iff_le_centralizer] at he
  rw [← he, isMulCommutative_iff]
  exact ⟨fun h _ hg => Subgroup.mem_centralizer_iff.mpr fun y hy =>
      congrArg Subtype.val (h ⟨y,hy⟩ ⟨_,hg⟩),
    fun h a b => Subtype.ext (Subgroup.mem_centralizer_iff.mp (h b.property) a.val a.property)⟩

theorem width_mul (hb : B.group ≤ M.group) (hu : M.group ≤ U.group) :
    B.width M * M.width U = B.width U := by
  apply Nat.eq_of_mul_eq_mul_left (Nat.card_pos (α := B.group))
  rw [B.width_exact M hb, M.width_exact U hu, B.width_exact U (hb.trans hu),
    ← Nat.mul_assoc, B.card_mul M hb, M.card_mul U hu, B.card_mul U (hb.trans hu)]

def EligibleAt (cap : ℕ) := IsMulCommutative (sectionGroup B.group U.group) → B.width U ≤ cap

def Eligible := B.EligibleAt U (x.N ^ 4)

theorem first_eligible (h : (bot x).group < U.group) : (bot x).Eligible U := by
  intro ha
  have hc := ((bot x).abelian_iff U).mp ha
  have hu : IsMulCommutative U.group := by
    rw [← Subgroup.le_centralizer_iff_isMulCommutative,
      ← Subgroup.commutator_eq_bot_iff_le_centralizer]
    exact bot_unique hc
  have he := x.primitive.abelian_card
    (by rw [RightAction.toPerm_ofPerm]; exact x.P.subtype_injective)
    (show U.group ≠ ⊥ from h.ne')
  have hs := (bot x).card_mul U h.le
  rw [Nat.card_fin] at he
  rw [← width_exact _ _ h.le, show (bot x).group = ⊥ from rfl, Subgroup.card_bot,
    Nat.one_mul, he] at hs
  exact hs.le.trans (x.rows.trans (Nat.le_self_pow (by decide) _))

end Node

namespace Splitter

variable (D : Splitter d k) (x : ImageTask d k) (B U : Node x)

theorem series_growth (h : B.group < U.group) (tail : Chain x.P x.b U.group) :
    let v := (D.series x B U h tail).1.sizes.prod
    tail.sizes.prod ≤ v ∧ (⁅U.group, U.group⁆ ≤ B.group → v = B.width U * tail.sizes.prod) := by
  induction B, U, h, tail using series.induct D x with
  | case1 B U h tail cost he hq =>
    rw [series, hq]
    change tail.sizes.prod ≤ (Chain.step (B.factor U he) tail).sizes.prod ∧ _
    simp only [Chain.sizes]
    split
    · rw [List.prod_cons]
      exact ⟨Nat.le_mul_of_pos_left _ Nat.card_pos, fun _ => by rw [B.width_exact U h.le]⟩
    · rename_i ha
      exact ⟨le_rfl, fun he => (ha ((B.abelian_iff U).mpr he)).elim⟩
  | case2 B U h tail cost M hl hu a z hy b w hw hq ih₁ ih₂ =>
    rw [hy] at ih₁
    rw [hw] at ih₂
    rw [series, hq]
    simp only [hy, hw] at ih₁ ih₂ ⊢
    refine ⟨ih₁.1.trans ih₂.1, fun he => ?_⟩
    rw [ih₂.2 ((Subgroup.commutator_mono hu.le hu.le).trans he),
      ih₁.2 (he.trans hl.le), ← Nat.mul_assoc, B.width_mul M U hl.le hu.le]

theorem series_eligible {cap : ℕ} (h : B.group < U.group) (tail : Chain x.P x.b U.group)
    (hc : (D.series x B U h tail).1.sizes.prod ≤ cap) : B.EligibleAt U cap := by
  intro ha
  have he := (D.series_growth x B U h tail).2 ((B.abelian_iff U).mp ha)
  rw [he] at hc
  exact (Nat.le_mul_of_pos_right _ tail.sizes_pos).trans hc

open GI.Bound

/-- The test is charged only on intervals actually needed by either traversal. -/
def Priced (r : Rates) :=
  ∀ x B U h, B.Eligible U → (D.ask x B U h).2 ≤ r.localPrice.work.eval (Scales.mk d).P x.N

theorem above_sizes (r : Rates) (ha : (D.affine r).AbelianBound)
    (F : First x) (h : IsMulCommutative F.U) :
    (D.above x F).1.sizes.prod ≤ x.N ^ 4 := by
  have he := ha x F h
  rw [Affine.series, Chain.sizes, ite_eq_left (F.abelian.mpr h), List.prod_cons] at he
  apply le_trans _ he
  apply le_trans _ (Nat.le_mul_of_pos_left _ Nat.card_pos)
  dsimp only [affine]
  cases D.above x F
  exact le_rfl

end Splitter

end GI.Tables.Fixed
