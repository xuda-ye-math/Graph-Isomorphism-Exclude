module

public import GIReduce.Bound.LogSquared.Frames

@[expose] public section

/-!
# The first dialogue, including every conversion

The number of occurrences is bounded in the original degree. Packet
sizes, and hence their conversion fees, may still use the larger scale.
-/

namespace GI.LogSquared.Exact
open GI.Faithful GI.Bound GI.Faithful.Ordinary
open GI.Quartic.Exact (parameters perform convert)
open GI.LogSquaredBudget (sum product power)

variable {d : ℕ} {c : Rules} {x : Faithful.Input d} {a b m u : ℕ}

theorem ordinary (n d k : ℕ) : (n+2)^k ≤ LogSquaredBudget 0 k n d := by
  simp [LogSquaredBudget]

theorem record {n M : ℕ} (p : Monomial) (h : M ≤ p.eval (scale d) n) :
    M ≤ LogSquaredBudget p.param p.size n d := by
  rw [LogSquaredBudget.scale]
  exact h.trans (p.mono_size _ (Nat.le_add_right _ _))

def cutA (c : Rules) (a b e : ℕ) :=
  0+((a+(Rules.anchor.param+0)*b)+(0+c.prices.bits.param*(16+e)))

def cutB (c : Rules) (b m e : ℕ) :=
  (65+e)+((0+(Rules.anchor.size+2+1)*b)+(2*m+(c.prices.bits.size*5)*(16+e))+1)+1

variable (hd : 5 ≤ d) (A : Ordinary.Exact.Solver c d) (e : ℕ) (layers : Monomial)

theorem initial (ha : Priced A a b m u) (t : Terminal x cutMonomial)
    (hl : d < x.degree) (hs : 1 ≤ x.degree)
    (f : ∀ j : Quartic.First (parameters c e layers) x, j.val.Reply) :
    (perform hd A e layers t hs).localCost f ≤
      LogSquaredBudget (cutA c a b e) (cutB c b m e) x.degree d ∧
    ((perform hd A e layers t hs).requests f).length ≤ (x.degree+2)^(2*m) := by
  rw [Quartic.Exact.perform_cost,Query.totalCost,Quartic.Exact.perform_requests,List.length_map]
  obtain ⟨hw,hc,_⟩ := ha.trace _ t.promote.compact t.frame (cut_exact t)
    (Query.induced (convert hd e layers t hs) f)
  have hc' := hc.trans ((Nat.pow_le_pow_left (small_cover _ _ hl) m).trans
    (pow_mul (x.degree+2) 2 m).ge)
  refine ⟨sum ((t.conversionFee_bound e).trans (ordinary _ d _))
    (sum (hw.trans (nested (anchor_le t (scale d)))) ?_),hc'⟩
  refine (Query.map_sum_le _ _ _ ?_).trans
    (product (hc'.trans (ordinary _ d _)) (power (le_refl
      (LogSquaredBudget c.prices.bits.param (c.prices.bits.size*5) x.degree d)) (16+e)))
  intro z _
  apply (z.val.conversionFee_bound e).trans
  apply Nat.pow_le_pow_left
  rw [LogSquaredBudget.scale,mul_comm c.prices.bits.size,pow_mul]
  exact z.property.bits.trans (c.prices.bits.mono_size _ (by
    simpa only [Rules.anchor,Monomial.eval,pow_zero,one_mul] using anchor_le t (scale d)))

end GI.LogSquared.Exact
