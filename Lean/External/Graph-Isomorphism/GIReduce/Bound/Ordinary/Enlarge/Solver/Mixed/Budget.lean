module

public import GIReduce.Bound.Height.Initial.Scale
public import GITheory.FPT.Classification
public import GITheory.FPT.Local
public import GIReduce.Bound.Ordinary.Enlarge.Solver.Mixed.Global
public import GIReduce.Bound.Ordinary.Enlarge.Solver.Raised.Schedule

@[expose] public section

/-!
# A fixed tariff for all returns and terminal top extensions

The domain of a later packet is priced directly at the root.
There is no polynomial substitution at an ordinary return.
-/

noncomputable section

namespace GI.Faithful.Ordinary.Frame

open GI.Simple GI.Bound GI.Tasks GI.Height GI.Faithful.Linked

variable {d a e : ℕ} {j u : Internal d} {R : Frame j} {F : Frame u}
    {p : Monomial} {r : Tables.Rates} {c : Rules}

namespace Mixed

set_option exponentiation.threshold 1024

variable {t : Raised.Plan}

structure Budget (t : Raised.Plan) (e : ℕ) : Prop where
  sparse : sparseExponent t.a 0 ≤ e
  domain : ∀ d N, (packet e).eval (Scales.mk d).P N ≤ t.domain.eval (Scales.mk d).P N
  depth : Raised.index (power e) ≤ t.depth

def prepare (t : Raised.Plan) (e : ℕ) : Raised.Plan :=
  { t with domain := packet e, depth := Raised.index (power e) }

theorem prepared (t : Raised.Plan) (he : sparseExponent t.a 0 ≤ e) : Budget (prepare t e) e :=
  ⟨he,fun _ _ => le_rfl,le_rfl⟩

theorem Budget.other (h : Budget t e) (q : Rules) : Budget {t with other := q} e :=
  ⟨h.sparse,h.domain,h.depth⟩

namespace Reached

variable {y : State} (h : Reached R e y)
    (models : GI.CFSG.Factors) (estimates : OuterBudget.EstimatesAt GI.CFSG.Scale.floor)
    (price : Budget t e)

include h models estimates price

theorem order :
    y.topLog + CurrentTop.increment (power e) d j.measure ≤
      R.topLog + CurrentTop.parameter d j.measure ^ t.depth := by
  have hx : CurrentTop.credit R.taskLabel ≤ GI.Bound.HeightScale.rankPower * Nat.log 2 j.measure := by
    apply le_trans _ (R.taskLabel_rank models estimates)
    exact Nat.add_le_add_left (by split <;> decide) _
  have h₁ := CurrentTop.original_total (p := power e) (d := d) hx
  rw [Nat.succ_mul] at h₁
  have h₂ := CurrentTop.trace_bound (current h models estimates)
  have ht := Nat.pow_le_pow_right ((by decide : 0 < 2).trans_le
    (CurrentTop.parameter_min d j.measure)) price.depth
  unfold Raised.index at ht
  omega

theorem top : y.topLog ≤ R.topLog + CurrentTop.parameter d j.measure ^ t.depth :=
  (Nat.le_add_right _ _).trans (order h models estimates price)

theorem terminal_wide {m z : ℕ} (hb : z + 1 ≤ (power e).eval (Scales.mk d).P j.measure)
    (ht : m ≤ y.topLog + CurrentTop.allowance d (z+1)) :
    m ≤ R.topLog + CurrentTop.parameter d j.measure ^ t.depth :=
  ht.trans ((Nat.add_le_add_left (CurrentTop.allowance_bound hb) _).trans
    (order h models estimates price))

theorem terminal {m z : ℕ} (hb : z + 1 ≤ (power e).eval (Scales.mk d).P j.measure)
    (ht : m ≤ y.topLog + 64 * CurrentTop.eta d * Nat.clog 2 (z+1)) :
    m ≤ R.topLog + CurrentTop.parameter d j.measure ^ t.depth :=
  ht.trans ((Nat.add_le_add_left (CurrentTop.increment_bound hb) _).trans
    (order h models estimates price))

omit h in
theorem raised (k : Reached R e (ordinary F)) (hc : u.measure ≤ j.measure ∨ u.Compact) :
    R.Raised F t.domain t.depth :=
  ⟨(full_measure models estimates k hc).trans (price.domain d j.measure),
    k.localOrder,top k models estimates price⟩

end Reached

end Mixed

end GI.Faithful.Ordinary.Frame
