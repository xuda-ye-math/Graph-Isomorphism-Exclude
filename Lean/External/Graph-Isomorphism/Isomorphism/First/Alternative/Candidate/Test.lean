module

public import Isomorphism.First.Alternative.Candidate.Power

@[expose] public section

/-!
# Testing a candidate against its parent

The current request carries the child degree. The saved word begins
with the parent degree. Neither field is consumed by the comparison.
-/

namespace GI.RAM.WindowGuard

def fourth := Program.seq (power 0 3) (transfer 3 2)
def cube (k : ℕ) := Program.seq (power (29+k) 2) (prependUnary 3 1)

theorem fourth_run (v : ℕ) (w : Bits) (s : State) (h : s.reg 0 = Codec.nat.put v ++ w)
    (h₂ : s.reg 2 = []) (h₃ : s.reg 3 = []) (h₄ : s.reg 4 = [])
    (h₅ : s.reg 5 = []) (ho : s.reg 25 = []) :
    RunsTo fourth s (s.set 2 (ones (v^4))) (122*(v+1)^4) := by
  have hp := power_run 0 3 v w s (by decide) (by decide) (by decide) h h₃ h₄ h₅ ho
  have he := hp.seq (transfer_exec _ (show 3 ≠ 2 by decide) _ (State.set_here ..)).within
  rw [State.set_set, State.set_eq _ h₃, State.set_other _ (show 2 ≠ 3 by decide),
    h₂, List.append_nil, ones_reverse, ones_length] at he
  have hm := Nat.pow_le_pow_left (show v ≤ v+1 by omega) 4
  have hn : 1 ≤ (v+1)^4 := Nat.one_le_pow _ _ (by omega)
  exact he.mono (by norm_num; omega)

theorem cube_run (k n : ℕ) (w : Bits) (s : State) (h : s.reg (29+k) = Codec.nat.put n ++ w)
    (h₁ : s.reg 1 = []) (h₃ : s.reg 3 = []) (h₄ : s.reg 4 = [])
    (h₅ : s.reg 5 = []) (ho : s.reg 25 = []) :
    RunsTo (cube k) s (s.set 1 (Codec.nat.put (n^3))) (99*(n+1)^3) := by
  have hp := power_run (29+k) 2 n w s (by omega) (by omega) (by omega) h h₃ h₄ h₅ ho
  have he := hp.seq (prependUnary_exec _ (show 3 ≠ 1 by decide) _ (State.set_here ..)).within
  rw [State.set_set, State.set_eq _ h₃, State.set_other _ (show 1 ≠ 3 by decide),
    h₁, List.append_nil] at he
  have hm := Nat.pow_le_pow_left (show n ≤ n+1 by omega) 3
  have hn : 1 ≤ (n+1)^3 := Nat.one_le_pow _ _ (by omega)
  exact he.mono (by norm_num; omega)

def test (k : ℕ) (yes no : Program) :=
  Program.seq fourth (.seq (cube k) (compare yes no))

theorem test_cost (n v N m : ℕ) (hn : n+1 ≤ N) (hv : v+1 ≤ N) :
    1 + 122*(v+1)^4 + (1 + 99*(n+1)^3 + (4*v^4 + 2*n^3 + 7 + m)) ≤
      236*N^4 + m := by
  have h₁ : 1 ≤ N^4 := Nat.one_le_pow _ _ (by omega)
  have h₂ := Nat.pow_le_pow_left hv 4
  have h₃ := (Nat.pow_le_pow_left hn 3).trans
    (Nat.pow_le_pow_right (by omega : 0 < N) (by decide : 3 ≤ 4))
  have h₄ := Nat.pow_le_pow_left (show v ≤ v+1 by omega) 4
  have h₅ := Nat.pow_le_pow_left (show n ≤ n+1 by omega) 3
  omega

theorem test_run (k n v N : ℕ) (w saved : Bits) {yes no : Program} {s t : State} {m : ℕ}
    (hn : n+1 ≤ N) (hv : v+1 ≤ N)
    (hx : s.reg (29+k) = Codec.nat.put n ++ saved) (hy : s.reg 0 = Codec.nat.put v ++ w)
    (hs : ∀ i, 1 ≤ i → i ≤ 25 → s.reg i = [])
    (exec : RunsTo (if v^4 ≤ n^3 then yes else no) s t m) :
    RunsTo (test k yes no) s t (236*N^4 + m) := by
  have h₁ := hs 1 (by decide) (by decide)
  have h₂ := hs 2 (by decide) (by decide)
  have h₃ := hs 3 (by decide) (by decide)
  have h₄ := hs 4 (by decide) (by decide)
  have h₅ := hs 5 (by decide) (by decide)
  have ho := hs 25 (by decide) (by decide)
  have he := fourth_run v w s hy h₂ h₃ h₄ h₅ ho
  have hc := cube_run k n saved (s.set 2 (ones (v^4)))
    (by rw [State.set_other _ (show 29+k ≠ 2 by omega), hx]) h₁ h₃ h₄ h₅ ho
  have ht := compare_run (v^4) (n^3) (yes := yes) (no := no) s t h₁ h₂ exec
  exact (he.seq (hc.seq ht)).mono (test_cost n v N m hn hv)

end GI.RAM.WindowGuard
