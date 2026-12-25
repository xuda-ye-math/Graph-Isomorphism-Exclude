module

public import GIReduce.Bound.Ordinary.Linear.Single

@[expose] public section

/-!
# Running the linear chain without a small-index hypothesis

All normal sections with affordable width or solvable conjugation
image are removed. If the simpler probes close the remaining quotient,
the chain is unwound. Otherwise the return pass is omitted and the
failed quotient has a large section with no solvable action below it.
-/

namespace GI.Faithful.TopQuestion

open GI.Faithful.Layer

variable {d N : ℕ} (t : TopQuestion d)

def forwardRounds (N : ℕ) :=
  t.linearSearch N + (t.quotientTask N).terminalVisits (N^26) + 4

def forwardCost (N e : ℕ) :=
  SmallWork.full ((allowance d N)^2) e (t.forwardRounds N) * t.perVisit

theorem forward_bound (h : t.measure ≤ N) (e : ℕ) :
    t.forwardCost N e ≤ (Layer.charge (actionRate e)).eval (Scales.mk d).F N := by
  apply le_trans _ (t.linear_price h (t.quotientTask N).listed_good.1 e)
  apply Nat.mul_le_mul_right
  apply Nat.mul_le_mul_right
  apply Nat.add_le_add_right
  unfold forwardRounds linearRounds
  exact Nat.add_le_add_right (Nat.add_le_add_left (Nat.le_add_right _ _) _) _

def runLinear (N e : ℕ) : Option t.Reply × ℕ :=
  match hz : (t.quotientTask N).tryTerminal (N^26) with
  | none => (none,t.forwardCost N e)
  | some _z =>
    let hg := (t.quotientTask N).tryTerminal_good hz
    (some (t.finishPairs (t.back hg.1).result.data),t.linearFee hg.1 e)

theorem runLinear_good (e : ℕ) {a : t.Reply} (h : (t.runLinear N e).1 = some a) :
    t.Good a := by
  unfold runLinear at h
  split at h
  · contradiction
  · rename_i he
    exact Option.some.inj h ▸ t.back_good ((t.quotientTask N).tryTerminal_good he).1

theorem runLinear_bound (h : t.measure ≤ N) (e : ℕ) :
    (t.runLinear N e).2 ≤ (Layer.charge (actionRate e)).eval (Scales.mk d).F N := by
  unfold runLinear
  split
  · exact t.forward_bound h e
  · exact t.linear_price h _ e

theorem runLinear_none (e : ℕ) :
    (t.runLinear N e).1 = none ↔ (t.quotientTask N).tryTerminal (N^26) = none := by
  unfold runLinear
  split <;> rename_i he <;> simp [he]

structure Blocked (N : ℕ) : Prop where
  failed : (t.quotientTask N).tryTerminal (N^26) = none
  large : allowance d N < (t.quotientTask N).J.order
  inconclusive : (t.quotientTask N).quick = none
  index : allowance d N < Relative.smaller (t.quotientTask N).left (t.quotientTask N).right

theorem blocked (e : ℕ) (h : (t.runLinear N e).1 = none) : t.Blocked N := by
  have hh := (t.runLinear_none e).mp h
  have hf := hh
  unfold tryTerminal at hh
  split at hh
  · contradiction
  rename_i ho
  split at hh
  · contradiction
  rename_i hq
  refine ⟨hf,lt_of_not_ge ho,hq,lt_of_not_ge ?_⟩
  intro he
  have ha := ((t.quotientTask N).scan_iff (allowance d N)).mpr he
  rw [show (t.quotientTask N).scan (allowance d N) = none from hh] at ha
  contradiction

namespace Blocked

variable {t} (h : t.Blocked N) (hn : t.measure ≤ N)

include h hn in
theorem nonsolvable : ¬ Group.IsSolvable t.J.cover.denote := by
  intro hs
  have he := h.failed
  rw [t.solvable_listed hn hs] at he
  contradiction

def obstruction (h : t.Blocked N) (hn : t.measure ≤ N) :
    {w : Barrier (t.quotientTask N).J (allowance d N) // w.NoSolvable} :=
  (t.chain N).barrier (t.chain N).ascending (by
    intro he
    have hu : (t.quotientTask N).J.order = 1 := by
      rw [TopBase.order_eq]
      change Nat.card (t.J.cover.group ⧸ (t.chain N).last.group) = 1
      rw [← Subgroup.index_eq_card,he,Subgroup.index_top]
    have hb := h.large
    have hm := Layer.min t hn
    omega)

end Blocked
end GI.Faithful.TopQuestion
