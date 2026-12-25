module

public import GIReduce.Abelian.Preliminary.Quartic.Marks.Price.Support
public import GIReduce.Bound.Height.Paired.Tariff
public import GIReduce.Bound.Ordinary.Enlarge.Quartic.Core
public import GIReduce.Bound.Ordinary.Nonprincipal.Rates

@[expose] public section

/-!
# Paying for a complete local comparison from the common late tariff

The panel needs only numerical bounds on its row count and uniform
width. No correspondence between the panel and a particular factor
decomposition of the frame is necessary.
-/

namespace GI.Faithful.Linked.Panel

open GI.Bound GI.Simple GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
  GI.Faithful.Ordinary.Frame.Stage GI.Faithful.Ordinary.Frame.Quartic

variable {G H Q : Type} [Group G] [Group H] [Group Q] {d a s k w e : ℕ}
    {D : Window Q k (k*w)} (P : Panel D G) (B : Panel D H)
    (M : Numbered d (s+k*w) G) (N : Numbered d (s+k*w) H) (U : Numbered d s Q)
    {j u : Internal d} {R : Frame j} {F : Frame u}
    {p : Monomial} {r : Tables.Rates} {c : Rules}

theorem heavy_options (ha : 126 ≤ a) (scope : R.Raised F p e)
    (budget : Raised.Budget a p e r c j)
    (hs : s ≤ u.measure) (hk : k ≤ u.measure^(13*12))
    (hw : w ≤ (F.maxLog + 1) * (Scales.mk d).P^(33+a))
    (ht : Nat.clog 2 (Nat.card Q) ≤ F.topLog)
    (hr : ∀ i, Nat.card {p : Fin (k*w) // D.owner p = i} ≤ w) :
    (P.paired B M N U).FocusOptions R c r (Raised.width a p) w := by
  let g := Matching.base r
  let m := Raised.width a p
  let y := Input.cube m
  let z := Input.cube y
  have hy := triple_le (g m) (g y) (g z) (Scales.mk d).P_pos (Frame.log_pos j)
  refine ⟨budget.support,budget.more,budget.further,
    heavy_local scope budget hw budget.more ((Nat.le_add_left _ _).trans
      ((Nat.le_add_right _ _).trans hy)),
    heavy_local scope budget hw budget.further ((Nat.le_add_left _ _).trans hy),
    ?_,(P.numbering B M N U).classBound,P.heavy_rows B M N U hr,?_,?_⟩
  · rw [Raised.width,Monomial.substitute_eval]
    exact (P.heavy_width B M N U ha hs hk hw).trans ((inputPower a).mono_size _ scope.measure)
  · intro hz
    exact ht.trans ((scope.initial hz).trans (Nat.pow_le_pow_right
      ((by decide : 0 < 2).trans_le (CurrentTop.parameter_min _ _)) budget.index))
  exact (heavy_cost ha hk hw ht).trans
    ((scope.transfer (reserve a)).trans (Nat.mul_le_mul_left _ budget.room))

theorem heavy_priced {t : Raised.Plan} (hd : 5 ≤ d) (ha : 126 ≤ t.a)
    (scope : R.Raised F (OrbitSolver.domain t) t.depth)
    (fits : Raised.Late.Fits j (Paired.tariff t.a (OrbitSolver.domain t) t.depth t.rates) t.other)
    (hs : s ≤ u.measure) (hk : k ≤ u.measure^(13*12))
    (hw : w ≤ (F.maxLog + 1) * (Scales.mk d).P^(33+t.a))
    (ht : Nat.clog 2 (Nat.card Q) ≤ F.topLog)
    (hr : ∀ i, Nat.card {p : Fin (k*w) // D.owner p = i} ≤ w) :
    (P.paired B M N U).FocusOptions R t.rules t.rates
      (Raised.width t.a (OrbitSolver.domain t)) w ∧
    (Paired.work t.rates (Raised.width t.a (OrbitSolver.domain t))).eval (Scales.mk d).F
      j.measure ≤ localWork t.other j ∧
    (Input.linkedCalls t.rates (Raised.width t.a (OrbitSolver.domain t))).eval (Scales.mk d).P
      j.measure ≤ localCalls t.other j := by
  have permit := (Paired.supplied t.a (OrbitSolver.domain t) t.depth t.rates j).widen
    (fits.toRulesWithin.trans (t.other_within j))
  exact ⟨P.heavy_options B M N U ha scope permit hs hk hw ht hr,
    fits.localWork.trans (previous_work hd t.other j),fits.localCalls⟩

end GI.Faithful.Linked.Panel
