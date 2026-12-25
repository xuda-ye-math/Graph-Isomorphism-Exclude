module

public import GIReduce.Vector.Homogeneous.Quartic.Enlarged.Cost
public import GIReduce.Vector.Homogeneous.Quartic.Enlarged.Sixth
public import GIReduce.Bound.Ordinary.Enlarge.Quartic.Paired

@[expose] public section

/-!
# Paired matching at an enlarged top

Local and top estimates are independent. The old root supplies the
local order budget, while the permitted raised top pays for the visible
permutation group. The width equation allows a single aggregate row
without renumbering its marks.
-/

namespace GI.Faithful.Linked.Panel

open GI.Bound GI.Simple GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
  GI.Faithful.Ordinary.Frame.Stage GI.Faithful.Ordinary.Frame.Quartic

variable {G H Q : Type} [Group G] [Group H] [Group Q] {d a s k w n e : ℕ}
    {D : Window Q k n} (P : Panel D G) (B : Panel D H)
    (M : Numbered d (s+n) G) (N : Numbered d (s+n) H) (U : Numbered d s Q)
    {j : Internal d} {R : Frame j} {p : Monomial} {r : Tables.Rates} {c : Rules}

theorem reached_options (ha : 126 ≤ a) (self : R.Raised R p e)
    (budget : Raised.Budget a p e r c j)
    (hs : s ≤ p.eval (Scales.mk d).P j.measure)
    (hk : k ≤ (p.eval (Scales.mk d).P j.measure)^(13*12))
    (hw : w ≤ (R.maxLog + 1) * (Scales.mk d).P^(33+a))
    (ht : Nat.clog 2 (Nat.card Q) ≤ R.topLog + CurrentTop.parameter d j.measure ^ e)
    (hn : n = k*w) (hr : ∀ i, Nat.card {p : Fin n // D.owner p = i} ≤ w) :
    (P.paired B M N U).FocusOptions R c r (Raised.width a p) w := by
  subst n
  let g := Matching.base r
  let m := Raised.width a p
  let y := Input.cube m
  let z := Input.cube y
  have hy := triple_le (g m) (g y) (g z) (Scales.mk d).P_pos (Frame.log_pos j)
  refine ⟨budget.support,budget.more,budget.further,
    heavy_local self budget hw budget.more ((Nat.le_add_left _ _).trans
      ((Nat.le_add_right _ _).trans hy)),
    heavy_local self budget hw budget.further ((Nat.le_add_left _ _).trans hy),
    ?_,(P.numbering B M N U).classBound,P.heavy_rows B M N U hr,?_,?_⟩
  · rw [Raised.width,Monomial.substitute_eval]
    exact P.reached_width B M N U ha self.measure hs hk hw
  · intro hz
    rw [hz,zero_add] at ht
    exact ht.trans (Nat.pow_le_pow_right
      ((by decide : 0 < 2).trans_le (CurrentTop.parameter_min _ _)) budget.index)
  exact (reached_cost ha self.measure hk hw ht).trans (Nat.mul_le_mul_left _ budget.room)

theorem reached_priced {t : Raised.Plan} (hd : 5 ≤ d) (ha : 126 ≤ t.a)
    (budget : Mixed.Budget t e) (allotted : Raised.Late.Available t (lateTable t) j)
    (hs : s ≤ (OrbitSolver.domain t).eval (Scales.mk d).P j.measure)
    (hk : k ≤ ((OrbitSolver.domain t).eval (Scales.mk d).P j.measure)^(13*12))
    (hw : w ≤ (R.maxLog + 1) * (Scales.mk d).P^(33+t.a))
    (ht : Nat.clog 2 (Nat.card Q) ≤ R.topLog + CurrentTop.parameter d j.measure ^ t.depth)
    (hn : n = k*w) (hr : ∀ i, Nat.card {p : Fin n // D.owner p = i} ≤ w) :
    (P.paired B M N U).FocusOptions R t.rules t.rates
      (Raised.width t.a (OrbitSolver.domain t)) w ∧
    (Paired.work t.rates (Raised.width t.a (OrbitSolver.domain t))).eval (Scales.mk d).F
      j.measure ≤ work t j / 6 ∧
    (Input.linkedCalls t.rates (Raised.width t.a (OrbitSolver.domain t))).eval (Scales.mk d).P
      j.measure ≤ calls t j / 6 := by
  have fits := Quartic.paired allotted
  have permit := (Paired.supplied t.a (OrbitSolver.domain t) t.depth t.rates j).widen
    (fits.toRulesWithin.trans (t.other_within j))
  exact ⟨P.reached_options B M N U ha (budget.self_raised R) permit hs hk hw ht hn hr,
    fits.localWork.trans ((previous_work hd t.other j).trans (half_stage_work hd budget j)),
    fits.localCalls.trans (half_stage_calls budget j)⟩

end GI.Faithful.Linked.Panel
