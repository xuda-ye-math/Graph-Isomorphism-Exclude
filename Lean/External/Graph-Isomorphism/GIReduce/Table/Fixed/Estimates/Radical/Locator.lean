module

public import GIReduce.Table.Fixed.Estimates.Radical.Threshold

@[expose] public section

/-!
# An order-only coordinate algorithm

The three-cycle locator and the seed finder need no automorphism
order estimate. Their price only involves polynomial powers of the
input degree and the numbering threshold.
-/

namespace GI.Tables.Fixed.Joint.OrderLocator

open GI.Simple GI.Bound GI.Tables.Fixed.Recognition

variable {H : Type} [Group H] {d a s N : ℕ} (r : Rates) (hd : 5 ≤ d)
    (bound : ExceptionalOrder.{0} d a)

def initial (r : Rates) := supplement r (Work.extra r)

def rates (r : Rates) (a : ℕ) := CoordinateCost.rates (initial r) a 0

def locate : Locator d a 0 where
  locate {_H} _ {s} x :=
    let w := x.seed
    let u := w.identifyOrder hd bound (Work.search r d)
    (u.1,u.2 + (CoordinateCost.atom (initial r) s + w.preparation a 0 (initial r)))

theorem price (x : Section d s H) (hn : 16 ≤ N) (hs : s + 1 ≤ N) :
    ((locate r hd bound).locate x).2 ≤ (rates r a).localPrice.work.eval (Scales.mk d).P N := by
  have hp := (Scales.mk d).P_pos
  have h₂ : 2 ≤ N := by omega
  have hu : (x.seed.identifyOrder hd bound (Work.search r d)).2 ≤
      (initial r).localPrice.work.eval (Scales.mk d).P N := by
    unfold Section.Seed.identifyOrder
    split
    · exact Nat.zero_le _
    · exact Work.priced r _ N hn hs
  apply le_trans _ (Monomial.plus_eval (initial r).localPrice.work
    (CoordinateCost.cost (initial r) a 0) hp h₂)
  apply Nat.add_le_add hu
  apply le_trans _ (Monomial.plus_eval _ _ hp h₂)
  exact Nat.add_le_add (CoordinateCost.atom_bound (initial r) hn hs)
    (x.seed.preparation_bound (initial r) hn hs)

theorem priced : (locate r hd bound).Priced (rates r a) :=
  fun x _ hn hs _ _ => price r hd bound x hn hs

end GI.Tables.Fixed.Joint.OrderLocator
