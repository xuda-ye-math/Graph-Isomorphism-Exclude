module

public import Isomorphism.First.Quartic.Guard.Select
public import Isomorphism.First.Alternative.Candidate.Test
public import GITheory.Bound.Intersection.Descent

@[expose] public section

/-!
# Machine decisions and faithful routes

At internal degrees at least five the threshold includes both trivial
degrees. A proposal reaches the fourth-power test only when its parent
failed the threshold. In that case one comparison distinguishes exactly
the recursive route from the direct fallback.
-/

namespace GI.RAM.QuarticGuard

open GI.Faithful GI.Quartic

variable {d n v : ℕ}

theorem entry_iff (hd : 5 ≤ d) (n v : ℕ) :
    n+2 ≤ requestScale d ↔
      route (requestScale d) n v = .trivial ∨ route (requestScale d) n v = .small := by
  rw [trivial_iff,small_iff]
  have := degree_le_request hd
  omega

theorem candidate_iff (hd : 5 ≤ d) (hlarge : requestScale d < n+2) (v : ℕ) :
    v^4 ≤ n^3 ↔ route (requestScale d) n v = .recurse := by
  rw [recurse_iff]
  have := degree_le_request hd
  omega

/-- The saved parent and the proposed child both survive the test.
The acceptance and rejection continuations start at the same state. -/
theorem candidate_run (k n v N : ℕ) (w saved : Bits) {yes no : Program}
    {s t : State} {m : ℕ} (hd : 5 ≤ d) (hlarge : requestScale d < n+2)
    (hn : n+1 ≤ N) (hv : v+1 ≤ N)
    (hx : s.reg (29+k) = Codec.nat.put n ++ saved) (hy : s.reg 0 = Codec.nat.put v ++ w)
    (hs : ∀ i, 1 ≤ i → i ≤ 25 → s.reg i = [])
    (exec : RunsTo (if route (requestScale d) n v = .recurse then yes else no) s t m) :
    RunsTo (WindowGuard.test k yes no) s t (236*N^4 + m) := by
  apply WindowGuard.test_run k n v N w saved hn hv hx hy hs
  simpa only [candidate_iff hd hlarge v] using exec

end GI.RAM.QuarticGuard
