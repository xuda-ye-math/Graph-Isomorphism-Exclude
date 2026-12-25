module

public import GIReduce.Table.Fixed.Power.PrimitivePrice
public import GIReduce.Table.Fixed.Split.Search

@[expose] public section

/-!
# Paying for normal splitting at the larger abelian bound

At image exponent k the actual traversal tests widths up to
(P N)^(k+4). A mass bound of N^(k+4) therefore pays for every abelian
interval. Only large perfect intervals surviving the elementary tests
use the one-element search.
-/

namespace GI.Tables.Fixed.Power

open GI.Faithful GI.Bound

variable {d k : ℕ} {r : Rates} (I : Search d k) (M : Merge r d)

theorem threshold (x : ImageTask d k) : x.N ^ (k + 3 + 1) ≤ SplitWork.threshold x :=
  Nat.le_mul_of_pos_left _ (Nat.pow_pos (Scales.mk d).P_pos)

def searchRates (r : Rates) (k : ℕ) := Splitter.rates (Search.rates r k)

def upper (r : Rates) := (I.splitter r).affine (Search.rates r k)

theorem above_sizes_at (r : Rates)
    (x : ImageTask d k) (F : First x) (h : IsMulCommutative F.U)
    (he : ((upper I r).series x F h).sizes.prod ≤ x.N ^ (k + 3 + 1)) :
    ((I.splitter r).above x F).1.sizes.prod ≤ SplitWork.threshold x := by
  rw [Affine.series, Chain.sizes, ite_eq_left (F.abelian.mpr h), List.prod_cons] at he
  apply le_trans _ (he.trans (threshold x))
  apply le_trans _ (Nat.le_mul_of_pos_left _ Nat.card_pos)
  dsimp only [upper,Splitter.affine]
  cases (I.splitter r).above x F
  exact le_rfl

theorem above_sizes (ha : Mass (upper I r) (k + 3))
    (x : ImageTask d k) (F : First x) (h : IsMulCommutative F.U) :
    ((I.splitter r).above x F).1.sizes.prod ≤ SplitWork.threshold x :=
  above_sizes_at I r x F h (ha _ _ _)

theorem upper_priced_at (hi : I.Priced r) (x : ImageTask d k)
    (F : First x) (h : IsMulCommutative F.U)
    (ha : ((upper I r).series x F h).sizes.prod ≤ x.N ^ (k + 3 + 1)) :
    ((upper I r).upper x F h).2 ≤
      (searchRates r k).localPrice.work.eval (Scales.mk d).P x.N := by
  have he := (I.splitter r).above_cost x (I.ask_price r hi x) F (above_sizes_at I r x F h ha)
  dsimp only [upper,Splitter.affine]
  cases hy : (I.splitter r).above x F with
  | mk tail z =>
    rw [hy] at he
    exact le_trans (Nat.add_le_add_left he _) (Splitter.price_bound x (Search.rates r k))

theorem upper_priced (hi : I.Priced r) (ha : Mass (upper I r) (k + 3)) :
    (upper I r).Priced (searchRates r k) :=
  fun x F h => upper_priced_at I hi x F h (ha x F h)

def merge (k : ℕ) : Merge (searchRates r k) d :=
  (M.widen (SplitWork.cost k r.operation)).widen (Splitter.cost (Search.rates r k))

theorem merge_correct (hm : M.Correct) : (merge M k).Correct :=
  Merge.correct_widen _ _ (M.correct_widen _ hm)

theorem merge_priced (hm : M.Priced) : (merge M k).Priced :=
  Merge.priced_widen _ _ (M.priced_widen _ hm)

variable (hd : 1 ≤ d)

def search : PrimitiveService (rates (searchRates r k) (k + 3)) d k :=
  primitive (I.splitter r).finder (upper I r) (k + 3) (merge M k) hd

theorem search_correct (hm : M.Correct) : (search I M hd).Correct :=
  primitive_correct _ _ _ _ _ (merge_correct M hm)

theorem search_priced (hi : I.Priced r) (ha : Mass (upper I r) (k + 3))
    (hm : M.Priced) : (search I M hd).Priced :=
  primitive_priced _ _ _ _ _
    ((I.splitter r).finder_price _ (I.priced r hi)) (upper_priced I hi ha) ha (merge_priced M hm)

end GI.Tables.Fixed.Power
