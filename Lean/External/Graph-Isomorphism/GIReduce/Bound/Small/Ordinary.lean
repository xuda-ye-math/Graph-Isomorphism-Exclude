module

public import GIReduce.Bound.Small.Unlisted
public import GIReduce.Bound.Small.Nonlocal
public import GITheory.Bound.Small.Projected

@[expose] public section

/-!
# Restricting the trivial-top service to large lifted intersections

Both tests use the encoded length of this question. A direct
equalizer pays for small cover degree. A capped relative-index
traversal pays for small quotient order, and for other instances
with small index of the intersection in either of the two inputs.
-/

namespace GI.Faithful

open GI.Bound

variable {d : ℕ}

namespace Internal

variable (j : Internal d)

def cap := projectedCap d j.measure

theorem cap_min : 16 ≤ j.cap :=
  j.min_measure.trans (Nat.le_mul_of_pos_left _ (Scales.mk d).F_pos)

theorem lists_le : j.left.generators.length + j.right.generators.length ≤ j.measure := by
  simp only [measure,payload,Payload.encode,Payload.bodyCodec,Payload.cosetCodec,Codec.pair,
    Codec.via,Codec.list,GeneratorCoset.project,List.length_append,List.length_map,Codec.nat_length]
  omega

def Beyond : Prop :=
  j.cap < 2^j.degree ∧ j.cap < Relative.smaller j.left j.right

theorem large_quotient (h : j.Beyond) : j.cap < Nat.card j.cover.denote :=
  h.2.trans_le (Relative.internal j)

def attempt :=
  if 2^j.degree ≤ j.cap then some j.direct else j.scan j.cap

theorem success {r : j.Reply} (hr : j.attempt = some r) : j.Good r := by
  unfold attempt at hr
  split at hr
  · exact Option.some.inj hr ▸ j.direct_good
  exact j.scan_good hr

theorem failed (h : j.attempt = none) : j.Beyond := by
  unfold attempt at h
  split at h
  · contradiction
  refine ⟨lt_of_not_ge ‹_›,lt_of_not_ge fun he => ?_⟩
  have hm := (j.scan_iff j.cap).mpr he
  rw [h] at hm
  contradiction

def count := if 2^j.degree ≤ j.cap then j.visits else 0

theorem count_bound : j.count ≤ j.cap^6 := by
  unfold count
  split
  · apply j.visits_bound.trans
    rw [Nat.mul_comm,pow_mul]
    exact Nat.pow_le_pow_left ‹_› _
  exact Nat.zero_le _

def fee (e : ℕ) := SmallWork.full j.cap e j.count

theorem fee_bound (e : ℕ) : j.fee e ≤ (Unlisted.charge e).eval (Scales.mk d).F j.measure := by
  rw [Unlisted.charge_eq]
  exact SmallWork.full_bound j.cap_min e j.count_bound

end Internal

def PriceScan (p : Prices) (e : ℕ) : Prices :=
  {p with work := (Unlisted.charge e).plus p.work}

def Parameters.withTests (p : Parameters) (e : ℕ) : Parameters :=
  {p with
    first := PriceScan p.first e
    second := PriceScan p.second e
    layers := (Unlisted.charge e).plus p.layers
    direct := LargeDirect.exponent p.fallback e p.direct}

structure LargeTop (p : Parameters) (d : ℕ) where
  expand (j : Internal d) : j.Beyond → Query (fun r : p.Request j => r.val.Reply) j.Reply

namespace LargeTop

variable {p : Parameters} {e : ℕ} (A : LargeTop p d)

def Correct : Prop :=
  ∀ (j : Internal d) h (f : ∀ r : p.Request j, r.val.Reply),
    (∀ r ∈ (A.expand j h).requests f, r.val.Good (f r)) →
      j.Good ((A.expand j h).run f)

def Priced : Prop :=
  ∀ (j : Internal d) h (f : ∀ r : p.Request j, r.val.Reply),
    Query.Within (fun r => r.val.measure) f (A.expand j h)
      (p.second.limits (Scales.mk d) j.measure)

def extend (e : ℕ) : TrivialTop (p.withTests e) d where
  expand j :=
    .charge (j.fee e) <|
      match h : j.attempt with
      | some r => .done r
      | none => A.expand j (j.failed h)

theorem correct (h : A.Correct) : (A.extend e).Correct := by
  intro j f hf
  dsimp only [extend,Query.run,Query.requests] at hf ⊢
  split at *
  · exact j.success ‹_›
  exact h _ _ f hf

theorem priced (h : A.Priced) : (A.extend e).Priced := by
  intro j f
  have ht := j.min_measure
  have hu := Monomial.plus_eval (Unlisted.charge e) p.second.work (Scales.mk d).F_pos
    (show 2 ≤ j.measure by omega)
  dsimp only [extend,Query.Within,Query.localCost,Query.requests]
  split
  · refine ⟨?_,Nat.zero_le _,fun _ hr => nomatch hr⟩
    exact (Nat.add_le_add (j.fee_bound e) (Nat.zero_le _)).trans hu
  obtain ⟨hw,hc,hs⟩ := h j _ f
  exact ⟨(Nat.add_le_add (j.fee_bound e) hw).trans hu,hc,hs⟩

end LargeTop
end GI.Faithful
