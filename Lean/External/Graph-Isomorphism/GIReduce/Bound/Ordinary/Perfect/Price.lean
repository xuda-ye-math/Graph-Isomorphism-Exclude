module

public import GIReduce.Bound.Ordinary.Perfect.Play

@[expose] public section

/-!
# Price of one diagonal comparison

Preparation uses the original domain for permutation sifting and d
for natural-letter recognition. The diagonal computation and all
answer processing are charged at the actual packet size.
-/

namespace GI.Faithful.Ordinary.Perfect

open GI.Bound GI.Faithful.Layer GI.Simple GI.Faithful.Inflated GI.Tables

def raise (p : Monomial) (e : ℕ) := (Monomial.mk 0 e).substitute p

theorem raise_eval (p : Monomial) (e T N : ℕ) :
    (raise p e).eval T N = (p.eval T N)^e := by
  rw [raise,Monomial.substitute_eval,Monomial.eval,pow_zero,one_mul]

def envelope (a : ℕ) : Monomial := raise ⟨1,13*26⟩ (capacityExponent 0 a)

def coordinates (a : ℕ) : Monomial := raise (envelope a) (max 97 (listingExponent*44)+1)

def raw (a : ℕ) : Monomial := raise ((dimension a).asWork) 5

def data (a : ℕ) : Monomial := ((Monomial.mk 0 13).plus ⟨0,13*108⟩).plus (raw a)

def localWork (a e : ℕ) : Monomial :=
  (coordinates a).plus (raise (data a) (16+e))

def price (a e : ℕ) : Monomial :=
  (localWork a e).plus (raise (raw a) (Plain.exponent e))

variable {d a : ℕ} (j : Internal d) (hd : 5 ≤ d)

theorem envelope_bound (a : ℕ) :
    capacity d 0 a (j.single hd).measure ≤ (envelope a).eval (Scales.mk d).F j.measure := by
  rw [envelope,raise_eval,Monomial.eval,pow_one,pow_mul]
  refine (capacity_bound hd ((by decide : 2 ≤ 16).trans (j.single hd).min_measure)).trans ?_
  exact Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (j.single_size hd) _)) _

variable {j hd} {c q : Rules} {F : Frame j}
    {L V : Slice (j.single hd).J} (v : PerfectStep L V) (bound : ExceptionalOrder.{0} d a)

theorem coordinate_price :
    preparation v a + (v.recover hd bound).2 ≤ (coordinates a).eval (Scales.mk d).F j.measure := by
  have hx := envelope_bound j hd a
  have hn := (by decide : 2 ≤ 16).trans (enough (k := 0) (a := a) (t := j.single hd) le_rfl)
  rw [coordinates,raise_eval]
  exact (Size.plus hn (preparation_bound v le_rfl)
    (recognition_le v hd bound le_rfl)).trans (Nat.pow_le_pow_left hx _)

variable (e : ℕ) (x : GeneratorCoset ((j.single hd).Source × (j.single hd).Source))

theorem raw_bound :
    (testOne hd v bound x).measure ≤ (raw a).eval (Scales.mk d).F j.measure := by
  rw [raw,raise_eval]
  exact (test_size _ _ _).trans (Nat.pow_le_pow_left ((degree_packet hd v bound x).trans
    ((dimension a).work_eval (sc := Scales.mk d) ((by decide : 2 ≤ 5).trans hd) _)) _)

private theorem cascade {x y z l m : ℕ} (hx : x ≤ y^m) (hy : y ≤ z^l) (T : ℕ) :
    x ≤ (Monomial.mk 0 (l*m)).eval T z := by
  rw [Monomial.eval,pow_zero,one_mul,pow_mul]
  exact hx.trans (Nat.pow_le_pow_left hy _)

theorem data_bound (hx : x.generators.length ≤ (j.single hd).measure^108) :
    (j.single hd).measure + x.generators.length + (testOne hd v bound x).measure ≤
      (data a).eval (Scales.mk d).F j.measure := by
  have hn := (by decide : 2 ≤ 16).trans j.min_measure
  have hf := (Scales.mk d).F_pos
  apply le_trans _ (Monomial.plus_eval _ _ hf hn)
  apply Nat.add_le_add _ (raw_bound v bound x)
  apply le_trans _ (Monomial.plus_eval _ _ hf hn)
  apply Nat.add_le_add _ (cascade hx (j.single_size hd) _)
  rw [Monomial.eval,pow_zero,one_mul]
  exact j.single_size hd

theorem local_bound (hx : x.generators.length ≤ (j.single hd).measure^108) :
    localFee bound e x v ≤ (localWork a e).eval (Scales.mk d).F j.measure := by
  apply le_trans _ (Monomial.plus_eval _ _ (Scales.mk d).F_pos
    ((by decide : 2 ≤ 16).trans j.min_measure))
  rw [raise_eval]
  exact Nat.add_le_add (coordinate_price v bound) (Nat.pow_le_pow_left (data_bound v bound x hx) _)

variable {v} (H : Support c q a j) (h : Narrow F hd c v) (z : (j.single hd).Pairs)
    (f : ∀ u : F.Request q, u.val.Reply)

theorem priced (hz : (j.single hd).ShortList z) :
    (play bound e z H h).localCost f ≤ (price a e).eval (Scales.mk d).F j.measure := by
  unfold play
  split
  · exact Nat.zero_le _
  · rename_i y he
    simp only [Query.localCost,Query.localCost_bind,Nat.add_zero]
    apply le_trans _ (Monomial.plus_eval _ _ (Scales.mk d).F_pos
      ((by decide : 2 ≤ 16).trans j.min_measure))
    rw [raise_eval]
    exact Nat.add_le_add (local_bound v bound e y (hz _ he))
      ((Plain.priced hd e (question bound y H h) f).1.trans
        (Nat.pow_le_pow_left (raw_bound v bound y) _))

end GI.Faithful.Ordinary.Perfect
