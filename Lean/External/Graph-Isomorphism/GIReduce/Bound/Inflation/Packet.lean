module

public import GIReduce.Bound.Inflation.Capacity

@[expose] public section

/-!
# Direct request, response and restricted-kernel sizes

The faithful packet and response have explicit bit encodings.
The restricted kernel is computed before compression on the same
permutation domains. Its length depends on the incoming correlated
list, even if the direct question itself compresses to one row.
-/

namespace GI.Faithful.Inflated

open GI.Faithful.Layer GI.Tables

variable {d k a N : ℕ} {t : TopQuestion d}
    (h : SmallIndex k N t) (he : t.J.cyclicLifts = []) {B U : Slice t.J}
    {w : PerfectStep B U} (D : w.Action a) (z : GeneratorCoset (t.Source × t.Source))

abbrev request (N : ℕ) := test (number t D N) (image t D) z

include h he in
theorem request_bound :
    (request D z N).degree + 2 ≤ capacity d k a N :=
  (Nat.add_le_add_right (test_bound t D h he z) 2).trans (le_max_right _ _)

include h he in
theorem request_bits : (request D z N).measure ≤ (capacity d k a N)^5 :=
  (test_size (number t D N) (image t D) z).trans (Nat.pow_le_pow_left
    (request_bound h he D z) _)

include h he in
theorem reply_bits (r : (request D z N).Reply) (hr : (request D z N).Good r) :
    ((request D z N).encodeReply r).length ≤ (capacity d k a N)^5 :=
  ((request D z N).reply_size r hr).trans (Nat.pow_le_pow_left (request_bound h he D z) _)

variable (hz : z.generators.length ≤ t.measure^108)

include h he hz in
theorem restricted_length :
    (restricted (number t D N) (image t D) z t.faithful t.faithful_injective).kernel.length ≤
      (capacity d k a N)^6 := by
  have h₂ : 2 ≤ capacity d k a N := (by decide : 2 ≤ 16).trans (enough h.1)
  have hm : t.points + t.points ≤ capacity d k a N :=
    (Size.up ((by decide : 2 ≤ 16).trans t.min_measure)
      (Size.add ((by decide : 2 ≤ 16).trans t.min_measure) t.points_bound t.points_bound)
      (by decide : 2+1 ≤ 26)).trans ((Layer.base t h.1).trans (base_le _ _ _ _))
  have hn := (Nat.le_add_right _ 2).trans (request_bound h he D z)
  have hl := (Layer.grow t h.1 hz (by decide : 108 ≤ 26*5)).trans
    (Nat.pow_le_pow_left (base_le d k a N) _)
  apply (kernel_length _ _ _ _ _).trans
  exact Size.plus h₂ hl (Size.mul (Size.add h₂ (Size.one hn) (Size.one hm))
    (Size.add h₂ (Size.one hm) (Size.one hn)))

include h he hz in
theorem lift_length (r : (request D z N).Reply) (hr : (request D z N).Good r)
    {y : GeneratorCoset (t.Source × t.Source)}
    (hy : lift (number t D N) (image t D) z t.faithful t.faithful_injective r = some y) :
    y.generators.length ≤ (capacity d k a N)^7 := by
  cases r with
  | none => contradiction
  | some r =>
    cases Option.some.inj hy
    change (List.map _ (List.map _ r.generators) ++ _).length ≤ _
    erw [List.length_append,List.length_map,List.length_map]
    have h₂ : 2 ≤ capacity d k a N := (by decide : 2 ≤ 16).trans (enough h.1)
    have hn := (Nat.le_add_right _ 2).trans (request_bound h he D z)
    exact Size.plus h₂ ((hr.2 r rfl).trans (Nat.pow_le_pow_left hn _))
      (restricted_length h he D z hz)

end GI.Faithful.Inflated
