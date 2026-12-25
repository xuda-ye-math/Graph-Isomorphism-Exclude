module

public import Isomorphism.First.Alternative.Direct.Compare

@[expose] public section

/-!
# Testing the recursive threshold with a fixed bit program

The comparison costs at most a quadratic in the degree and parameter.
It leaves the entire state unchanged for the chosen continuation,
including the pending stack suffix.
-/

namespace GI.RAM.WindowGuard

def select (yes no : Program) : Program :=
  .seq argument (.seq parameter (compare yes no))

theorem arithmetic (n d : ℕ) :
    1 + (64*n + 60) + (1 + 100*(d+2)^2 +
      (4*Nat.clog 2 (n+2) + 2*(Scales.mk d).r^2 + 7)) ≤ 200*(n+2+d)^2 := by
  have hn := logSize_le n
  have hd : (Scales.mk d).r ≤ d+1 := logSize_le d
  have hr := Nat.pow_le_pow_left hd 2
  nlinarith [Nat.zero_le (n*d)]

theorem select_run (n d : ℕ) (w : Bits) {yes no : Program} {s t : State} {m : ℕ}
    (hn : s.reg 0 = Codec.nat.put n ++ w) (hd : s.reg 26 = Codec.nat.put d)
    (hs : ∀ i, 1 ≤ i → i ≤ 25 → s.reg i = [])
    (exec : RunsTo (if n+2 ≤ (Scales.mk d).P then yes else no) s t m) :
    RunsTo (select yes no) s t (200*(n+2+d)^2 + m) := by
  have h₁ := hs 1 (by decide) (by decide)
  have h₂ := hs 2 (by decide) (by decide)
  have h₃ := hs 3 (by decide) (by decide)
  have h₄ := hs 4 (by decide) (by decide)
  have h₅ := hs 5 (by decide) (by decide)
  have ho := hs 25 (by decide) (by decide)
  have he : Nat.clog 2 (n+2) ≤ (Scales.mk d).r^2 ↔ n+2 ≤ (Scales.mk d).P :=
    Nat.clog_le_iff_le_pow (by decide)
  have ha := argument_run n w s hn h₂ h₃ h₄ h₅ ho
  have hp := parameter_run d (s.set 2 (ones (Nat.clog 2 (n+2)))) hd h₁ h₃ h₄ h₅ ho
  have hc := compare_run (Nat.clog 2 (n+2)) ((Scales.mk d).r^2)
    (yes := yes) (no := no) s t (m := m) h₁ h₂ (by simpa only [he] using exec)
  exact (ha.seq (hp.seq hc)).mono (by have := arithmetic n d; omega)

end GI.RAM.WindowGuard
