module

public import GIReduce.Bound.LogSquared.Wide.StairResume

@[expose] public section

/-!
# One remaining inequality for a whole frame

The top is trivial and the local contribution occupies a single slot.
After the two early tests fail, the index inequality therefore decides
whether the next call can already be issued.
-/

set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire
open GI.Faithful GI.Faithful.Ordinary

variable {d : ℕ} (j : Internal d) (hd : 5 ≤ d) (c : Rules)

theorem whole_fits (hr : Origin.Residual (whole j) c hd) :
    Stair.Fits (whole j) hd c ↔
      Stair.upper (whole j) hd ≤ (d + 2 + Nat.clog 2 j.measure)^c.index := by
  refine ⟨fun h => h.2 (((whole j).topCount_eq hd).trans (whole_top j)),?_⟩
  intro h
  by_contra hn
  have hard : Stair.Hard (whole j) hd c := ⟨hr,hn⟩
  exact (hard.narrow (c.ambient.pos (Nat.succ_pos _) (Nat.succ_pos _))).2.not_ge h

end GI.LogSquared.Wide.Wire
