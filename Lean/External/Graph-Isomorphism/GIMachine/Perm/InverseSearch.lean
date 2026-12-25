module

public import GIMachine.Perm.InverseStep

@[expose] public section

/-!
# Correctness and termination of the preimage loop

A candidate survives as a lower bound on the descending counter until its
unique hit. The proof uses bijectivity only to justify this invariant.
-/

namespace GI.RAM.Inverse

variable {n : Nat} {σ : Equiv.Perm (Fin n)} {y : Fin n} {s : State}

def search : Program := .loop (.nonempty 8) step

theorem search_exec (h : Ready s σ y) (m : Nat) (hm : m ≤ n)
    (lower : (σ.symm y).val < m) (hc : s.reg 8 = ones m) :
    RunsTo search s (result s (σ.symm y)) (m * (stepCost n + 1) + 1) := by
  induction m generalizing s with
  | zero => omega
  | succ m ih =>
    let x : Fin n := ⟨m, hm⟩
    have e := step_exec h x hc
    have test : Test.eval s (.nonempty 8) = true := by simp [Test.eval, hc, ones_succ]
    rw [Nat.succ_mul]
    by_cases hit : σ x = y
    · rw [ite_eq_left hit] at e
      have eq : σ.symm y = x := by rw [← hit, Equiv.symm_apply_apply]
      rw [eq]
      have stop : Executes search (result s x) (result s x) 1 :=
        .loop_stop (by simp [Test.eval, result])
      exact (RunsTo.loop_step test e stop.within).mono (by omega)
    · rw [ite_eq_right hit] at e
      have ne : (σ.symm y).val ≠ m := by
        intro eq
        have hx : σ.symm y = x := Fin.ext eq
        exact hit (by rw [← hx, Equiv.apply_symm_apply])
      have rest := ih (h.counter (ones m)) (by omega) (by omega) (State.set_here ..)
      have r := RunsTo.loop_step test e rest
      simp only [result, State.set_set] at r
      exact r.mono (by omega)

def point : Program :=
  .seq (copy 7 8 4) (.seq search (.seq (clear 3) (transfer 9 3)))

def pointCost (n : Nat) := n * (stepCost n + 1) + 20*n + 9

theorem point_exec (h : Ready s σ y) (h7 : s.reg 7 = ones n) (h8 : s.reg 8 = []) :
    RunsTo point s (s.set 3 (ones ((σ.symm y).val+1))) (pointCost n) := by
  have cp := copy_exec s (i := 7) (j := 8) (k := 4) (by decide) (by decide) (by decide) h.tmp
  rw [h7, h8, ones_length, List.append_nil] at cp
  have scan := search_exec (h.counter (ones n)) n le_rfl (σ.symm y).isLt (State.set_here ..)
  simp only [result, State.set_set, s.set_eq h8] at scan
  have tail := (clear_exec (s.set 9 (ones ((σ.symm y).val + 1))) 3 (ones (y.val + 1)) (by simp [h.target])).seq
    (transfer_exec _ (show 9 ≠ 3 by decide) (ones ((σ.symm y).val + 1)) (by simp))
  simp [ones_length, ones_reverse, State.swap_set _ (show 3 ≠ 9 by decide), s.set_eq h.result] at tail
  exact (cp.within.seq (scan.seq tail.within)).mono (by unfold pointCost; omega)

theorem point_spec (table : s.reg 0 = (Codec.permutation n).put σ)
    (h7 : s.reg 7 = ones n) (clean : ∀ i, 5 ≤ i → i ≠ 7 → s.reg i = []) :
    ComputesEntry s point σ.symm (pointCost n) := by
  intro t ht h4 y hy
  have empty : ∀ i, 5 ≤ i → i ≠ 7 → t.reg i = [] :=
    fun i h hi => (ht i (Or.inr h)).trans (clean i h hi)
  exact point_exec (s := t) (σ := σ) (y := y)
    ⟨(ht 0 (by decide)).trans table, hy, h4, empty _ (by decide) (by decide),
      empty _ (by decide) (by decide), empty _ (by decide) (by decide),
      empty _ (by decide) (by decide), empty _ (by decide) (by decide)⟩
    ((ht 7 (by decide)).trans h7) (empty _ (by decide) (by decide))

end GI.RAM.Inverse
