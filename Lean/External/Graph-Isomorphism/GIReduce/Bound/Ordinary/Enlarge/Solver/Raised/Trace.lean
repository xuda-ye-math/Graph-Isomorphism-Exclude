module

public import GIReduce.Bound.Height.Initial.Scale
public import GITheory.FPT.Classification
public import GITheory.FPT.Local
public import GIReduce.Bound.Ordinary.Enlarge.Solver.Raised.Scope

@[expose] public section

/-!
# Accumulated top order without a supplied execution tree

The trace starts at the original numbered frame. Its credit bound
uses the initial potential estimate directly. One additional
increment is reserved for the terminal extension.
-/

namespace GI.Faithful.Ordinary.Frame

open GI.Simple GI.Bound GI.Tasks GI.Height GI.Faithful.Linked

variable {d a e : ℕ} {j u : Internal d} {R : Frame j} {F : Frame u}
    {p : Monomial} {r : Tables.Rates} {c : Rules}

namespace Raised

open CurrentTop

set_option exponentiation.threshold 1024

noncomputable def index (p : Monomial) := GI.Bound.HeightScale.logPower + CurrentTop.exponent p

variable {q : Monomial} (models : GI.CFSG.Factors) (estimates : OuterBudget.EstimatesAt GI.CFSG.Scale.floor)
    (h : CurrentTop.Trace p d j.measure R.taskLabel R.topLog F.taskLabel F.topLog)

include h models estimates

theorem traced_order :
    F.topLog + CurrentTop.increment p d j.measure ≤
      R.topLog + CurrentTop.parameter d j.measure ^ index p := by
  have hx : CurrentTop.credit R.taskLabel ≤ GI.Bound.HeightScale.rankPower * Nat.log 2 j.measure := by
    apply le_trans _ (R.taskLabel_rank models estimates)
    exact Nat.add_le_add_left (by split <;> decide) _
  have h₁ := CurrentTop.original_total (p := p) (d := d) hx
  rw [Nat.succ_mul] at h₁
  have h₂ := CurrentTop.trace_bound h
  unfold index
  omega

theorem traced (hm : u.measure ≤ q.eval (Scales.mk d).P j.measure)
    (hl : F.maxLog ≤ R.maxLog) : R.Raised F q (index p) :=
  ⟨hm,hl,(Nat.le_add_right _ _).trans (traced_order models estimates h)⟩

theorem terminal_index (hz : R.topLog = 0) {m z : ℕ}
    (hb : z + 1 ≤ p.eval (Scales.mk d).P j.measure)
    (ht : m ≤ F.topLog + 64 * CurrentTop.eta d * Nat.clog 2 (z+1)) :
    m ≤ CurrentTop.parameter d j.measure ^ index p := by
  have hr := traced_order models estimates h
  rw [hz,Nat.zero_add] at hr
  exact ht.trans ((Nat.add_le_add_left (CurrentTop.increment_bound hb) _).trans hr)

end Raised

theorem OrdinaryEdge.top_trace {q : Monomial} {v : Internal d} {G : Frame v}
    (h : CurrentTop.Trace q d j.measure R.taskLabel R.topLog F.taskLabel F.topLog)
    (z : F.OrdinaryEdge G a) :
    CurrentTop.Trace q d j.measure R.taskLabel R.topLog G.taskLabel G.topLog :=
  .extend h (.restrict z.step z.top)

theorem OrdinaryPath.top_trace {q : Monomial} {v : Internal d} {G : Frame v} {n : ℕ}
    (h : CurrentTop.Trace q d j.measure R.taskLabel R.topLog F.taskLabel F.topLog)
    (z : F.OrdinaryPath a G n) :
    CurrentTop.Trace q d j.measure R.taskLabel R.topLog G.taskLabel G.topLog := by
  induction z with
  | root => exact h
  | next _ y ih => exact y.top_trace ih

end GI.Faithful.Ordinary.Frame
