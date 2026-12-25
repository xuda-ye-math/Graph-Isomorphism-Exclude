module

public import GIReduce.Vector.Homogeneous.Quartic.Terminal.Table.Row.Rates.Price
public import GIReduce.Table.Charges

@[expose] public section

/-!
# Fitting the compressed computation into the table interface

Even a constant initial envelope is enlarged enough to cover the
original table. Compression then removes every degree-dependent factor
from the size of an individual request. Only the number of requests and
the local work use the rounded scales.
-/

namespace GI.Vector.Homogeneous.Terminal.Row

open GI.Faithful GI.Tables GI.Bound GI.Quartic

open Conversion

theorem within (op a : ℕ) {d n s k : ℕ} {G : Type} [Group G] {R : Numbered k s G}
    {t : Tables.Input G} {α : Type} (q : Dialogue d (rates op a d) n G k α)
    (hd : 5 ≤ d) (hn : t.measure R ≤ n) (h : Singles q)
    (hp : ∀ f, Query.Within (fun z => z.val.measure R) f q
      ⟨amount d a (t.measure R),amount d a (t.measure R),amount d a (t.measure R)⟩) :
    Priced R (Compress.apply R t q) := by
  let W := amount d (height a) (t.measure R)
  have hp' : 0 < requestScale d := lt_of_lt_of_le (by decide) (two_le_request hd)
  have ht : 0 < t.measure R := lt_of_lt_of_le (by decide) (t.min_measure R)
  have low : t.measure R ≤ W :=
    (Nat.le_mul_of_pos_left _ hp').trans (Nat.le_self_pow (by unfold height; omega) _)
  have high : amount d a (t.measure R) ≤ W :=
    Nat.pow_le_pow_right (Nat.mul_pos hp' ht) (le_max_right _ _)
  have cap : ∀ f, Query.Within (fun z => z.val.measure R) f q ⟨W,W,W⟩ :=
    fun f => Charges.raise (hp f) high high high
  have hb : W ≤ amount d (height a) n := Nat.pow_le_pow_left (Nat.mul_le_mul_left _ hn) _
  intro f
  have localBound : W ^ Compress.fee op ≤ (rates op a d).mixed.work.eval (Scales.mk d).F n :=
    (Nat.pow_le_pow_left hb _).trans (work_lower op a d n)
  have countBound := hb.trans (calls_lower op a d n)
  have bitBound : t.measure R ^ Compress.bits ≤
      (rates op a d).localPrice.bits.eval (Scales.mk d).P n := by
    change _ ≤ (Scales.mk d).P ^ 0 * n ^ Compress.bits
    rw [pow_zero,one_mul]
    exact Nat.pow_le_pow_left hn _
  exact Charges.raise (Compress.within R t q h low cap f) localBound countBound bitBound

end GI.Vector.Homogeneous.Terminal.Row
