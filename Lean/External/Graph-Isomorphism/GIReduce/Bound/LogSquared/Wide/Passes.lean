module

public import GIReduce.Bound.LogSquared.Wide.Round

@[expose] public section

/-!
# Two passes with a polynomial number of rows

Only the local projection is solved at the row parameter. The
intermediate presentation and the recursive child both use d.
-/

set_option autoImplicit false
namespace GI.LogSquared.Wide
open GI.Faithful
variable {G H : Type} [Group G] [Group H] {d D s q : ℕ}
open GI.Bound GI.Faithful.Ordinary
variable {w e : ℕ} {c : Rules} {j : Internal d} {F : Frame j}
variable {a b m u i l : ℕ}

variable (A : Solver c d w) (hd : 5 ≤ d) (e : ℕ)
    (S : Project (width d w) c.index) (hs : S.Correct)
    (j : Internal d) (f : ∀ y, Quartic.ProposedReply (params c w e) j y)
    (z : Packet (whole j) c w)

open GI.LogSquaredBudget (sum product)

theorem round_price (ha : Priced A a b m u) (hp : S.Priced i l) (hj : j.Compact) :
    (round A hd e S hs j).localCost f ≤
      LogSquaredBudget (Exact.wholeA c a m (i*(w+1+2)^2) l e) (Exact.wholeB c b m l e)
        j.measure d ∧
    ((round A hd e S hs j).requests f).length ≤ (d+2+j.degree)^m ∧
    ∀ y ∈ (round A hd e S hs j).requests f,
      Second (params c w e).domains d j.measure j.logOrder y.val.degree := by
  obtain ⟨hw,hc,_⟩ := ha.trace j hj (whole j) (whole_exact j)
    (Query.induced (localStep hd e S hs j) f)
  rw [round,Query.localCost_substitute,Query.requests_substitute]
  refine ⟨sum hw ((Query.map_sum_le _ _ _ ?_).trans (product (hc.trans (Exact.covering j m))
    (le_refl (LogSquaredBudget (Exact.projA c (i*(w+1+2)^2) l e)
      (Exact.projB c l e) j.measure d)))),?_,?_⟩
  · intro v _
    exact local_price hd e S hs j f v hp
  · refine (Query.flatMap_length_le _ _ 1 ?_).trans ((Nat.mul_one _).le.trans hc)
    intro v _
    rw [localStep,Query.reindex_requests,List.length_map]
    exact branching _ _ _ _ _ _ _
  intro y hy
  obtain ⟨v,_,hy⟩ := List.mem_flatMap.mp hy
  rw [localStep,Query.reindex_requests] at hy
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp hy
  change Second _ _ _ _ x.val.degree
  rw [x.property]
  exact whole_shape v e

def passes : Enumeration.Passes (params c w e) d where
  cut x hx := perform A hd e (terminal hd x hx) (terminal_sharp hd hx) hx.le
  whole j := round A hd e S hs j

theorem correct (ha : Correct A) : (passes A hd e S hs).Correct where
  cut _ _ f := perform_good A hd e _ _ _ f ha
  whole j f := round_good A hd e S hs j f ha

theorem priced (ha : Priced A a b m u) (hp : S.Priced i l) :
    Pass.Priced (passes A hd e S hs)
      (Exact.cutA c a b e) (Exact.cutB c b m e) (2*m) (2*u)
      (Exact.wholeA c a m (i*(w+1+2)^2) l e) (Exact.wholeB c b m l e) m where
  cut x hx hl f := cut_priced A hd e (terminal hd x hx) (terminal_sharp hd hx) hx.le f ha hl
  whole j hj f := round_price A hd e S hs j f ha hp hj

end GI.LogSquared.Wide
