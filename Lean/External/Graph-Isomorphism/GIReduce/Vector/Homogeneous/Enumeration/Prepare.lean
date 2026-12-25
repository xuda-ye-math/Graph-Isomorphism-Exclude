module

public import GIReduce.Vector.Homogeneous.Enumeration.Chain
public import GIReduce.Vector.Homogeneous.Enumeration.Dispatch

@[expose] public section

/-!
# Preparing the radical at fixed automorphism bounds

The order locator distinguishes small simple groups from natural
alternating groups. Its fixed exponent is the only family-dependent
constant. The interval below a trivial radical is explicitly empty.
-/

namespace GI.Vector.Homogeneous.Terminal.Row.Enumeration

open GI.Tables GI.Bound GI.Tables.Fixed GI.Tables.Fixed.Quartic GI.Tables.Fixed.Radical

variable {d k a : ℕ}

structure Prepared (x : ImageTask d k) (a : ℕ) where
  z : Done x a
  path : Interval x z.base
  price : ℕ

variable (r : Rates) (hd : 5 ≤ d) (aut : GI.Simple.ExceptionalAut.{0} d a) (x : ImageTask d 10)

def prepare : Prepared x a :=
  let z := Radical.Cost.run (Prefix.splitRates r a) hd aut.order x
  letI := z.1.base.leTest (Node.bot x)
  if h : z.1.base.group ≤ (Node.bot x).group then ⟨z.1,.empty h,z.2⟩
  else
    let I := (Prefix.find r d a).splitter (Prefix.splitRates r a)
    let t := I.refineBelow x (Node.bot x) z.1.base (lt_of_le_not_ge bot_le h)
    ⟨z.1,.nonempty t.1,t.2 + z.2⟩

theorem prepare_result : (prepare r hd aut x).z = (Radical.Cost.run (Prefix.splitRates r a) hd aut.order x).1 := by
  dsimp only [prepare]
  split <;> rfl

theorem prepare_priced :
    (prepare r hd aut x).price ≤ (Prefix.baseRates r a).localPrice.work.eval (Scales.mk d).P x.N := by
  let I := Prefix.find r d a
  let z := Radical.Cost.run (Prefix.splitRates r a) hd aut.order x
  have hsize : Nat.card z.1.base.group ≤ SplitWork.threshold x :=
    z.1.toState.small_uniform.trans ((Nat.pow_le_pow_left x.rows 14).trans (Power.threshold x))
  have hb := Radical.Cost.priced (Prefix.splitRates r a) hd aut.order x
  have hn : 2 ≤ x.N := le_trans (by decide) x.min_size
  apply le_trans _ (Monomial.plus_eval (Power.searchRates (Prefix.splitRates r a) 10).localPrice.work
    (Radical.Cost.total (Prefix.splitRates r a) a) (Scales.mk d).P_pos hn)
  dsimp only [prepare]
  split
  · exact hb.trans (Nat.le_add_left _ _)
  rename_i h
  apply Nat.add_le_add _ hb
  have he := (I.splitter (Prefix.splitRates r a)).prefix_cost x
    (I.ask_price (Prefix.splitRates r a) (AtomSearch.priced (Prefix.jointRates r a)) x) (Node.bot x) z.1.base
    (lt_of_le_not_ge bot_le h) hsize
  have hu := Splitter.price_bound x (Search.rates (Prefix.splitRates r a) 10)
  apply le_trans ((Nat.le_add_right _ _).trans he)
  apply le_trans _ ((Nat.le_add_left _ _).trans hu)
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ ((Nat.sub_le _ _).trans z.1.base.rank_bound))

end GI.Vector.Homogeneous.Terminal.Row.Enumeration
