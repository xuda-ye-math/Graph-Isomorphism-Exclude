module

public import GIReduce.Table.Quartic.Listed
public import GIReduce.Table.Quartic.Width
public import GIReduce.Table.Fixed.Prefix.Prepare
public import GIReduce.Table.Fixed.Estimates.Search.Price

@[expose] public section

/-!
# Preparing the primitive traversal

Compute the radical and its simultaneous columns first. Refine just the
solvable interval, returning an empty interval at a trivial radical.
The first-factor witness used for the affine estimate is proof data.
-/

namespace GI.Tables.Fixed.Quartic

open GI.Bound GI.Tables.Fixed.Radical

variable {d k : ℕ}

inductive Interval (x : ImageTask d k) (U : Node x)
  | empty (h : U.group ≤ (Node.bot x).group)
  | nonempty (tree : Prefix (Node.bot x) U)

structure Prepared (x : ImageTask d k) where
  z : Done x (exponent d)
  path : Interval x z.base
  price : ℕ

def splitRates (r : Rates) := supplement r (AtomSearch.extra r)

def baseRates (r : Rates) (d : ℕ) := Prefix.preparedRates (splitRates r) 10 (exponent d)

variable (r : Rates) (x : ImageTask d 10)

def prepare : Prepared x :=
  let z := decompose (splitRates r) x
  letI := z.1.base.leTest (Node.bot x)
  if h : z.1.base.group ≤ (Node.bot x).group then ⟨z.1,.empty h,z.2⟩
  else
    let I := (AtomSearch.search r d 10).splitter (splitRates r)
    let t := I.refineBelow x (Node.bot x) z.1.base (lt_of_le_not_ge bot_le h)
    ⟨z.1,.nonempty t.1,t.2 + z.2⟩

theorem prepare_result : (prepare r x).z = (decompose (splitRates r) x).1 := by
  dsimp only [prepare]
  split <;> rfl

theorem prepare_priced (hd : 5 ≤ d) :
    (prepare r x).price ≤ (baseRates r d).localPrice.work.eval (Scales.mk d).P x.N := by
  let I := AtomSearch.search r d 10
  let z := decompose (splitRates r) x
  have hsize : Nat.card z.1.base.group ≤ SplitWork.threshold x :=
    z.1.toState.small_uniform.trans ((Nat.pow_le_pow_left x.rows 14).trans (Power.threshold x))
  have hb := decompose_priced (splitRates r) hd x
  have hn : 2 ≤ x.N := le_trans (by decide) x.min_size
  apply le_trans _ (Monomial.plus_eval (Power.searchRates (splitRates r) 10).localPrice.work
    (Radical.Cost.total (splitRates r) (exponent d)) (Scales.mk d).P_pos hn)
  dsimp only [prepare]
  split
  · exact hb.trans (Nat.le_add_left _ _)
  rename_i h
  apply Nat.add_le_add _ hb
  have he := (I.splitter (splitRates r)).prefix_cost x
    (I.ask_price (splitRates r) (AtomSearch.priced r) x) (Node.bot x) z.1.base
    (lt_of_le_not_ge bot_le h) hsize
  have hu := Splitter.price_bound x (Search.rates (splitRates r) 10)
  apply le_trans ((Nat.le_add_right _ _).trans he)
  apply le_trans _ ((Nat.le_add_left _ _).trans hu)
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ ((Nat.sub_le _ _).trans z.1.base.rank_bound))

end GI.Tables.Fixed.Quartic
