module

public import GIE.Model.Graphs
public import GIE.Model.Answers
public import GIModel.LogSquared
public import GIMachine.Execution

@[expose] public section

/-! # One program for all orders and all excluded clique sizes -/

namespace GIE

open GI

def FullBound (p : RAM.Program) (a c : ℕ) : Prop :=
  ∀ (n h r s : ℕ) (G : SimpleGraph (Fin r)) (H : SimpleGraph (Fin s)) (input : Bits),
    3 ≤ h → r ≤ n → s ≤ n →
    ExcludesCliqueSubdivision G h → ExcludesCliqueSubdivision H h →
    PairEncoding G H input → FullAnswers p G H input (LogSquaredBudget a c n h)

def UniformExclusion : Prop := ∃ (p : RAM.Program) (a c : ℕ), FullBound p a c

variable {p : RAM.Program} {a c r s : ℕ} {G : SimpleGraph (Fin r)} {H : SimpleGraph (Fin s)}
    {input : Bits}

theorem at_actual_order :
    FullBound p a c ↔
    ∀ (h r s : ℕ) (G : SimpleGraph (Fin r)) (H : SimpleGraph (Fin s)) (x : Rows r) (y : Rows s),
      3 ≤ h → ExcludesCliqueSubdivision G h → ExcludesCliqueSubdivision H h →
      Presents x G → Presents y H →
      FullAnswers p G H (encodePair x y) (LogSquaredBudget a c (max r s) h) := by
  constructor
  · intro hb h r s G H x y hh eg eh px py
    exact hb _ _ _ _ G H _ hh (le_max_left ..) (le_max_right ..) eg eh ⟨x,y,px,py,rfl⟩
  · rintro hb n h r s G H _ hh hr hs eg eh ⟨x,y,px,py,rfl⟩
    obtain ⟨z,hz,k,t,rn,out,cost⟩ := hb h r s G H x y hh eg eh px py
    exact ⟨z,hz,k,t,rn,out,cost.trans (LogSquaredBudget.mono (max_le hr hs) le_rfl)⟩

/-- The promise controls the price only. The program must answer every legal pair. -/
theorem FullBound.total (hb : FullBound p a c) (hw : PairEncoding G H input) :
    FullAnswers p G H input (LogSquaredBudget a c (max r s) (max 3 (max r s + 1))) :=
  hb _ _ _ _ G H _ (le_max_left ..) (le_max_left ..) (le_max_right ..)
    (excludes_of_lt G (by omega)) (excludes_of_lt H (by omega)) hw

/-- A direct observation of the evaluator with the inputs, address charges and output bits. -/
theorem FullBound.execution (hb : FullBound p a c) {n h : ℕ} (hh : 3 ≤ h)
    (hr : r ≤ n) (hs : s ≤ n) (eg : ExcludesCliqueSubdivision G h)
    (eh : ExcludesCliqueSubdivision H h) (hw : PairEncoding G H input) :
    let limit := 2 ^ (a * (Nat.clog 2 (h+2))^2) * (n+2)^c
    ∃ (k : ℕ) (t : RAM.State) (z : FullReply r s),
      RAM.run limit ⟨[p],RAM.State.initial input⟩ = some (k,t) ∧
      input.length + k + (t.reg 1).length ≤ limit ∧
      (reply r s).decode (t.reg 1) = some z ∧ FullCorrect G H z := by
  obtain ⟨z,hz,k,t,rn,out,cost⟩ := hb n h r s G H input hh hr hs eg eh hw
  rw [← out] at cost
  exact ⟨k,t,z,rn.run_eq (LogSquaredBudget a c n h) (by omega),cost,
    (reply r s).decode_iff.mpr out,hz⟩

end GIE
