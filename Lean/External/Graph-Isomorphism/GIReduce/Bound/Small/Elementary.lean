module

public import GIReduce.Bound.Intersection.ShortEncoding
public import GITheory.Bound.Intersection.Quick
public import GITheory.Bound.Cost.Polynomial

@[expose] public section

/-!
# Elementary exits for I3

The upper bound here uses the order of the actual permutation cover of
the wreath product. A small quotient index alone would give no such bound.
The complete lifted answer fits in a degree-polynomial number of rows.
-/

namespace GI

instance {G : Type*} [DecidableEq G] {q : ℕ} : DecidableEq (Wreath G (Fin q)) :=
  (Wreath.asPair G (Fin q)).decidableEq

namespace Faithful.TopQuestion

variable {d : ℕ} (t : TopQuestion d)

abbrev Source := Wreath t.J.cover.group (Fin t.q)

def Good (r : t.Reply) : Prop :=
  t.Exact r ∧ ∀ a, r = some a → a.generators.length ≤ t.measure ^ 4

def quick : Option t.Reply := Quick.check t.left t.right

theorem quick_good {r : t.Reply} (h : t.quick = some r) : t.Good r := by
  have hs := Quick.sound t.left t.right h
  refine ⟨hs.1, ?_⟩
  intro c hc
  apply le_trans _ (Nat.le_self_pow (by decide) _)
  have h := t.lists_le
  rcases hs.2 c hc with rfl | rfl <;> omega

theorem quick_charge : Quick.charge t.left t.right ≤ t.measure ^ 5 := by
  have he := t.lists_le
  have hn := t.min_measure
  have hm := Nat.mul_le_mul_right t.measure hn
  have hl : t.left.generators.length + 1 ≤ t.measure ^ 2 := by rw [Nat.pow_two]; omega
  have hr : t.right.generators.length + 1 ≤ t.measure ^ 2 := by rw [Nat.pow_two]; omega
  rw [Nat.pow_succ', show 4 = 2 + 2 from rfl, Nat.pow_add]
  exact Nat.mul_le_mul hn (Nat.mul_le_mul hl hr)

/-- The test computes an integer upper bound for the logarithm of the cover order. -/
def affordable : Prop :=
  t.J.degree * Nat.clog 2 (t.J.degree + 2) * t.q + t.q * Nat.clog 2 (t.q + 2) ≤ d

instance : Decidable t.affordable := inferInstanceAs (Decidable (_ ≤ _))

def cardinalBound := t.J.degree.factorial ^ t.q * t.q.factorial

theorem card_le : Nat.card t.Source ≤ t.cardinalBound := by
  rw [Source, Wreath.card, Nat.card_fin]
  apply Nat.mul_le_mul_right
  apply Nat.pow_le_pow_left
  apply le_trans t.J.cover.group.card_le_card_group
  rw [Nat.card_perm, Nat.card_fin]

theorem cardinalBound_le (h : t.affordable) : t.cardinalBound ≤ (Scales.mk d).W := by
  apply le_trans _ (Nat.pow_le_pow_right (show 0 < 2 by decide) h)
  rw [Nat.pow_add, Nat.pow_mul 2 (_ * _)]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left (Enumeration.factorial_le (le_refl _)) _)
    (Enumeration.factorial_le (le_refl _))

def exhaustive : t.Reply := Enumeration.solve t.cardinalBound t.left t.right

theorem exhaustive_good : t.Good t.exhaustive := by
  refine ⟨Enumeration.solve_exact t.card_le _ _, ?_⟩
  intro a ha
  rw [exhaustive, Enumeration.solve, Option.map_eq_some_iff] at ha
  obtain ⟨w, _, rfl⟩ := ha
  have he := compressWith_length (Wreath.numbered t.q t.J.cover.group.subtype)
    (Wreath.numbered_injective _ _ t.J.cover.group.subtype_injective)
    (Enumeration.member_spec t.card_le)
    (Enumeration.common t.cardinalBound t.left.generators t.right.generators)
  have hn := t.degree_le
  have hm := Nat.mul_le_mul (show t.q ≤ t.measure by omega)
    (show t.J.degree + 1 ≤ t.measure by omega)
  rw [Nat.card_fin] at he
  rw [Nat.mul_succ, Nat.add_comm] at hm
  rw [show 4 = 2 + 2 from rfl, Nat.pow_add, Nat.pow_two]
  exact le_trans he (Nat.mul_le_mul hm hm)

/-- Primitive work in the exhaustive branch, allowing six extra powers
of packet size for operations on rows of explicit permutations. -/
def exhaustiveCharge :=
  Enumeration.charge t.cardinalBound t.left t.right * t.measure ^ 6

theorem exhaustive_charge (hd : 5 ≤ d) (h : t.affordable) :
    t.exhaustiveCharge ≤ Bound.Monomial.eval ⟨13, 19⟩ (Scales.mk d).F t.measure := by
  let sc := Scales.mk d
  have hw : 32 ≤ sc.W := Nat.pow_le_pow_right (show 0 < 2 by decide) hd
  have hn := t.min_measure
  have hw' : sc.W ≤ sc.W * t.measure := Nat.le_mul_of_pos_right _ (by omega)
  have hn' : t.measure ≤ sc.W * t.measure := Nat.le_mul_of_pos_left _ (by omega)
  have hl := t.lists_le
  have hcharge := Enumeration.charge_bound (le_trans hw hw') t.card_le
    (le_trans (t.cardinalBound_le h) hw') t.left t.right (by omega) (by omega)
  rw [Nat.mul_pow] at hcharge
  rw [exhaustiveCharge, Bound.Monomial.eval]
  change _ ≤ sc.F ^ 13 * t.measure ^ (13 + 6)
  rw [Nat.pow_add, ← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _
    (le_trans hcharge (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left sc.W_le_F _)))

end Faithful.TopQuestion

end GI
