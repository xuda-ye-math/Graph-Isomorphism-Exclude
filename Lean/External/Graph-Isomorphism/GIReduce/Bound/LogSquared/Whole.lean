module

public import GIReduce.Bound.LogSquared.Project

@[expose] public section

/-!
# The second dialogue at the cost of the intermediate record

The number of continuing branches remains polynomial in the covering
degree. Only the work estimate uses the size of the entire packet.
-/

namespace GI.LogSquared.Exact
open GI.Faithful GI.Bound GI.Faithful.Ordinary
open GI.Quartic.Exact (parameters wholeTop asSecond)
open GI.Quartic (Request ProposedReply localSize)
open GI.LogSquaredBudget (sum product power)

variable {d : ℕ} {c : Rules} {a b m u i l : ℕ}

theorem covering (j : Internal d) (m : ℕ) :
    (d+2+j.degree)^m ≤ LogSquaredBudget ((1+0)*m) ((0+1+1)*m) j.measure d := by
  have hd : d+2 ≤ LogSquaredBudget 1 0 j.measure d := by
    rw [LogSquaredBudget.scale,pow_one,pow_zero,mul_one]
    exact (Scales.mk d).degree_le_P
  have hj : j.degree ≤ LogSquaredBudget 0 1 j.measure d := by
    simpa [LogSquaredBudget] using j.degree_le_measure.trans (Nat.le_add_right _ 2)
  exact power (sum hd hj) m

theorem length_max (j : Internal d) (z : (whole j).Request c) :
    max j.measure z.val.measure ≤ (c.prices.bits.plus ⟨0,1⟩).eval (scale d) (j.measure+2) := by
  have ht := Monomial.plus_eval c.prices.bits ⟨0,1⟩ (Scales.mk d).P_pos
    (by omega : 2 ≤ j.measure+2)
  rw [show (Monomial.mk 0 1).eval (Scales.mk d).P (j.measure+2) = j.measure+2 by
    simp [Monomial.eval]] at ht
  apply le_trans _ ht
  exact max_le (by omega) (((record c.prices.bits z.property.bits).trans
    (LogSquaredBudget.scale _ _ _ _).le).trans (Nat.le_add_right _ _))

def box (c : Rules) := c.prices.bits.plus ⟨0,1⟩
def projA (c : Rules) (i l e : ℕ) := i+0+((box c).param+0)*(l+(8+e)+1)
def projB (c : Rules) (l e : ℕ) := 0+((box c).size+2+1)*(l+(8+e)+1)
def wholeA (c : Rules) (a m i l e : ℕ) := a+((1+0)*m+projA c i l e)
def wholeB (c : Rules) (b m l e : ℕ) := b+((0+1+1)*m+projB c l e)+1

variable (hd : 5 ≤ d) (A : Ordinary.Exact.Solver c d) (e : ℕ) (layers : Monomial)
    (S : Project d c.index) (j : Internal d)
    (f : ∀ y, ProposedReply (parameters c e layers) j y)

theorem whole_price (ha : Priced A a b m u) (hs : S.Correct) (hp : S.Priced i l)
    (hj : j.Compact) :
    let q := Project.reduce hd S j (wholeTop hd A e layers)
    q.localCost f ≤ LogSquaredBudget (wholeA c a m i l e) (wholeB c b m l e) j.measure d ∧
    (q.requests f).length ≤ (d+2+j.degree)^m ∧
    ∀ y ∈ q.requests f, Second (parameters c e layers).domains d j.measure j.logOrder y.val.degree := by
  dsimp only
  let g := Query.induced (Project.resolve (p := parameters c e layers) hd S j) f
  obtain ⟨hw,hc,cert⟩ := ha.trace j hj (whole j) (whole_exact j)
    (fun z => g (asSecond hd e layers j z))
  refine ⟨?_,?_,?_⟩
  · unfold Project.reduce
    rw [Query.localCost_substitute,Quartic.Exact.whole_cost]
    refine sum hw ((Query.map_sum_le _ _ _ ?_).trans (product ?_ (le_refl
      (LogSquaredBudget (projA c i l e) (projB c l e) j.measure d))))
    · intro r hr
      rw [Quartic.Exact.whole_requests] at hr
      obtain ⟨z,_,rfl⟩ := List.mem_map.mp hr
      have hb : localSize j (asSecond hd e layers j z) ≤ (box c).eval (scale d) (j.measure+2) :=
        length_max j z
      have hprice := Project.price hd S j (asSecond hd e layers j z) f hs hp
      exact hprice.trans (nested (u := i+0) (v := l+(8+e)+1) hb)
    · rw [Quartic.Exact.whole_requests,List.length_map]
      exact hc.trans (covering j m)
  · apply (Project.calls hd S j f _).trans
    rw [Quartic.Exact.whole_requests,List.length_map]
    exact hc
  · intro y hy
    unfold Project.reduce at hy
    rw [Query.requests_substitute] at hy
    obtain ⟨r,hr,hy⟩ := List.mem_flatMap.mp hy
    rw [Project.degree hd S j r f y hy]
    rw [Quartic.Exact.whole_requests] at hr
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hr
    exact diagonal e layers j z (cert z hz).1

end GI.LogSquared.Exact
