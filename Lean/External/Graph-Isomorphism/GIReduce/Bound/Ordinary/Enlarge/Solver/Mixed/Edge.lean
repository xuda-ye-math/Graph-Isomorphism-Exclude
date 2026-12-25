module

public import GITheory.FPT.Ledger
public import GIReduce.Bound.Ordinary.Enlarge.Solver.Mixed.Construct

@[expose] public section

/-!
# Edge certificates for C, R and V paths

The rank pays for every edge leaving a C or R task. The separate
current-top credit pays for an attachment from a vector task.
Transfers need neither kind of credit.
-/

noncomputable section

namespace GI.Faithful.Ordinary.Frame

open GI.Simple GI.Bound GI.Tasks GI.Height GI.Faithful.Linked

variable {d a e : ℕ} {j u : Internal d} {R : Frame j} {F : Frame u}
    {p : Monomial} {r : Tables.Rates} {c : Rules}

namespace Mixed

variable {A : ℕ} {x y : State}

def State.tokens (x : State) := x.label.rank + CurrentTop.credit x.label

theorem tokens_le (h : y.label.Step x.label) : y.tokens ≤ x.tokens :=
  Nat.add_le_add ((Nat.le_add_right _ _).trans (Label.step_rank h)) (CurrentTop.credit_le h)

theorem tokens_drop (h : y.label.Step x.label) (hx : x.label.kind ≠ .vector) :
    y.tokens + 1 ≤ x.tokens := by
  have hs := Label.step_rank h
  rw [Label.counted,ite_eq_right hx] at hs
  have hc := CurrentTop.credit_le h
  unfold State.tokens
  omega

theorem tokens_attach (h : y.label.Step x.label) (hy : y.label.kind = .preliminary) :
    y.tokens + 1 ≤ x.tokens := by
  have hs := Label.step_rank h
  have hc := CurrentTop.credit_lt h hy
  unfold State.tokens
  omega

structure Edge (d A : ℕ) (x y : State) : Prop where
  step : y.label.Step x.label
  localOrder : y.localLog ≤ x.localLog
  order : y.topLog ≤ x.topLog ∨
    x.label.kind = .vector ∧ y.label.kind = .preliminary ∧
    ∃ b, b ≤ x.cost A ∧ y.topLog ≤ x.topLog + CurrentTop.allowance d b
  change : Transfer x y ∨ y.tokens + 1 ≤ x.tokens ∧ Growth A x y

namespace Edge

theorem expansion (hs : y.label.Step x.label) (hx : x.label.kind ≠ .vector)
    (hl : y.localLog ≤ x.localLog) (ho : y.topLog ≤ x.topLog)
    (hg : Growth A x y) : Edge d A x y :=
  ⟨hs,hl,.inl ho,.inr ⟨tokens_drop hs hx,hg⟩⟩

theorem forward (hs : y.label.Step x.label) (hl : y.localLog ≤ x.localLog)
    (ho : y.topLog ≤ x.topLog) (ht : Transfer x y) : Edge d A x y :=
  ⟨hs,hl,.inl ho,.inl ht⟩

theorem attachment_wide (hs : y.label.Step x.label) (hx : x.label.kind = .vector)
    (hy : y.label.kind = .preliminary) (hl : y.localLog ≤ x.localLog)
    {b : ℕ} (hA : 0 < A) (hb : b ≤ x.mass)
    (ho : y.topLog ≤ x.topLog + CurrentTop.allowance d b)
    (hg : Growth A x y) : Edge d A x y :=
  ⟨hs,hl,.inr ⟨hx,hy,b,hb.trans ((x.mass_le A hA).trans (x.weight_le A)),ho⟩,
    .inr ⟨tokens_attach hs hy,hg⟩⟩

theorem attachment (hs : y.label.Step x.label) (hx : x.label.kind = .vector)
    (hy : y.label.kind = .preliminary) (hl : y.localLog ≤ x.localLog)
    {b : ℕ} (hA : 0 < A) (hb : b ≤ x.mass)
    (ho : y.topLog ≤ x.topLog + 32 * CurrentTop.eta d * Nat.clog 2 b)
    (hg : Growth A x y) : Edge d A x y :=
  attachment_wide hs hx hy hl hA hb
    (ho.trans (Nat.add_le_add_left (CurrentTop.primitive_allowance d b) _)) hg

theorem current (h : Edge d A x y) {N : ℕ} (hc : x.cost A ≤ p.eval (Scales.mk d).P N) :
    CurrentTop.Edge p d N x.label y.label x.topLog y.topLog := by
  rcases h.order with h0 | ⟨hx,hy,b,hb,ho⟩
  · exact .restrict h.step h0
  exact .attachWide h.step hx hy b (hb.trans hc) ho

theorem ordinary_step (h : R.OrdinaryEdge F a)
    (he : (Scales.mk d).P ^ sparseExponent a 0 ≤ A) :
    Edge d A (ordinary R) (ordinary F) := by
  apply expansion h.step (by intro hh; cases hh) h.localOrder h.top
  have hm : F.taskMass ≤ GI.CFSG.Scale.massGrowth*R.taskMass :=
    h.mass.trans (Nat.mul_le_mul_right _ ((by decide : 2^18 ≤ 2^49).trans GI.CFSG.Scale.massGrowth_ge))
  rcases h.domain with ⟨hc,hw⟩ | hc
  · exact .quotient hm h.degree hw (hc.trans (Nat.mul_le_mul_right _ ((by decide : 4 ≤ 2^49).trans GI.CFSG.Scale.massGrowth_ge)))
  exact .reset hm h.degree F.slotWidth_le (hc.trans (Nat.add_le_add_left
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ he)) _))

end Edge

end Mixed

end GI.Faithful.Ordinary.Frame
