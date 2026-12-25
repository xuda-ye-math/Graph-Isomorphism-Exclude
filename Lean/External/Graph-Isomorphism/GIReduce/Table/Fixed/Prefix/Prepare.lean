module

public import GIReduce.Table.Fixed.Prefix.Upper
public import GIReduce.Table.Fixed.Power.Search

@[expose] public section

/-!
# Preparing the radical and its lower series on an affine image

An abelian minimal normal subgroup is contained in the computed radical.
This gives a strict initial interval. Its order bound of b^14 puts
every split below the normal-split threshold for k at least ten.
The image-only preparation is charged once for the whole traversal.
-/

namespace GI.Tables.Fixed.Prefix

open GI.Faithful GI.Bound GI.Tables.Fixed.Radical

variable {d k a : ℕ} {r : Rates}

structure Prepared (x : ImageTask d k) (a : ℕ) where
  z : Done x a
  tree : Prefix (Node.bot x) z.base
  price : ℕ

theorem strict_bot {x : ImageTask d k} (z : Done x a) (F : First x)
    (hf : IsMulCommutative F.U) : (Node.bot x).group < z.base.group := by
  have := F.normal
  have : Group.IsSolvable F.U := Group.isSolvable_of_comm (isMulCommutative_iff.mp hf)
  exact lt_of_lt_of_le (bot_lt_iff_ne_bot.mpr F.minimal.nontrivial) (z.largest F.U)

def prepare (I : Search d k) (r : Rates) (hd : 5 ≤ d) (aut : Simple.ExceptionalAut d a)
    (x : ImageTask d k) (F : First x) (hf : IsMulCommutative F.U) : Prepared x a :=
  let y := Radical.Cost.run r hd aut.order x
  let T := (I.splitter r).refineBelow x (Node.bot x) y.1.base (strict_bot y.1 F hf)
  ⟨y.1,T.1,T.2 + y.2⟩

def preparedRates (r : Rates) (k a : ℕ) :=
  supplement (Power.searchRates r k) (Radical.Cost.total r a)

variable (I : Search d k) (r : Rates) (hd : 5 ≤ d) (aut : Simple.ExceptionalAut d a)
    (x : ImageTask d k) (F : First x) (hf : IsMulCommutative F.U)

theorem prepare_priced (hi : I.Priced r) (hk : 10 ≤ k) :
    (prepare I r hd aut x F hf).price ≤
      (preparedRates r k a).localPrice.work.eval (Scales.mk d).P x.N := by
  let y := Radical.Cost.run r hd aut.order x
  have hn : 2 ≤ x.N := le_trans (by decide) x.min_size
  have hsize : Nat.card y.1.base.group ≤ SplitWork.threshold x :=
    (y.1.toState.small F hf).trans ((Nat.pow_le_pow_left x.rows 14).trans
      ((Nat.pow_le_pow_right (by omega : 0 < x.N) (by omega : 14 ≤ k + 3 + 1)).trans
        (Power.threshold x)))
  have he := (I.splitter r).prefix_cost x (I.ask_price r hi x) (Node.bot x) y.1.base
    (strict_bot y.1 F hf) hsize
  have hu := Splitter.price_bound x (Search.rates r k)
  apply le_trans _ (Monomial.plus_eval _ _ (Scales.mk d).P_pos hn)
  apply Nat.add_le_add _ (Radical.Cost.priced r hd aut.order x)
  apply le_trans ((Nat.le_add_right _ _).trans he)
  apply le_trans _ ((Nat.le_add_left _ _).trans hu)
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ ((Nat.sub_le _ _).trans y.1.base.rank_bound))

theorem finder_priced (hi : I.Priced r) :
    (I.splitter r).finder.Priced (preparedRates r k a) := by
  intro y
  have h := (I.splitter r).finder_price _ (I.priced r hi) y
  exact h.trans ((Nat.le_add_right _ _).trans
    (Monomial.plus_eval _ _ (Scales.mk d).P_pos (le_trans (by decide) y.min_size)))

end GI.Tables.Fixed.Prefix
