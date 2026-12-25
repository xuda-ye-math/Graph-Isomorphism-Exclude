module

public import GIReduce.Bound.Enumeration.Inflation.Step

@[expose] public section

/-!
# A common visit bound for one step
-/

noncomputable section

namespace GI.Enumeration.Inflation

open GI.Faithful GI.Faithful.Layer GI.Tables GI.Simple

variable {d k N b : ℕ} {t : TopQuestion d} {B U : Slice t.J}

open GI.Faithful.Inflated (Mode AffineSolver)

variable (main : GI.CFSG.Factors) (hd : 5 ≤ d) (h : SmallIndex k N t) (he : t.J.cyclicLifts = [])
    (A : AffineSolver d k) (ha : A.Priced b) (e : ℕ)
    (hb : t.J.cover.denominator ≤ B.group) (hu : B.group ≤ U.group)
    (m : Mode (allowance d N) B U) (z : t.AtSlice U)

theorem step_price :
    (step main hd h he A ha e hb hu m z).data.visits ≤ z.data.visits +
      (capacity d k N)^stepExponent k b e := by
  have h₂ : 2 ≤ capacity d k N :=
    (by decide : 2 ≤ 16).trans (enough k (t.min_measure.trans h.1))
  have hv := visit_bound h hd
  have hl := Size.up h₂ ((t.affineRate_bound h.1).trans
    (Nat.pow_le_pow_left (ordinary_le hd k N) _)) (le_max_left 200 b)
  have hn := Size.up h₂ (affine_bound (N := N) (k := k) (b := b) hd) (le_max_right 200 b)
  have h₁ := Size.one (show 1 ≤ capacity d k N by omega)
  cases m with
  | basic m =>
    cases m with
    | listed =>
      exact (TopQuestion.AtSlice.step_visits B hu z).trans
        (Nat.add_le_add_left (Size.up h₂ hv ((Nat.le_add_right _ _).trans (le_max_left _ _))) _)
    | linear hs v =>
      exact (Inflated.linear_visits hu z (t.leaves B U hs v)).trans
        (Nat.add_le_add_left (Size.up h₂ (Size.mul hv (Size.plus h₂ h₁ hl)) (le_max_left _ _)) _)
  | vector v _ _ =>
    exact (Inflated.linear_visits hu z (Inflated.leaves t h he B U hb A ha)).trans
      (Nat.add_le_add_left (Size.up h₂ (Size.mul hv (Size.plus h₂ h₁ hn)) (le_max_left _ _)) _)
  | chief w _ =>
    exact (chief_price main hd e w z h he).trans
      (Nat.add_le_add_left (Nat.pow_le_pow_right (Nat.lt_of_succ_lt (Nat.lt_of_succ_le h₂)) (le_max_right _ _)) _)

end GI.Enumeration.Inflation
