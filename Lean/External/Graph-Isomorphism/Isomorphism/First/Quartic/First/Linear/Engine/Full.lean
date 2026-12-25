module

public import Isomorphism.First.Quartic.First.Linear.Engine.Basic

@[expose] public section

/-!
# The full chain as a prescribed-endpoint traversal

The two forward searches make the same choices when their endpoints
agree. The same raw pair transition also implements both return paths.
This lets the machine use one controller for the internal attempt and
for the prescribed kernel.
-/

namespace GI.Quartic.Large.Linear.Engine

open GI.Faithful GI.Faithful.Layer

variable {d cap : ℕ} {J : TopBase d} {B : Slice J}

def full : {U : Slice J} → LinearPlan cap U → Stairs cap (.full J) U
  | _, .done U h => .done U h
  | _, .stop U w h s => .stop U w h s
  | _, .step U w m p => .step U w m (full p)

theorem full_last (p : LinearPlan cap B) : (full p).last = p.last := by
  induction p with
  | done | stop => rfl
  | step _ _ _ _ ih => exact ih

theorem full_build (cap : ℕ) (B : Slice J) (hle : B.group ≤ (Slice.full J).group) :
    full (LinearPlan.build cap B) = Stairs.build cap (.full J) B hle := by
  suffices ∀ n (U : Slice J) (h : U.group ≤ (Slice.full J).group),
      J.degree^2 - U.rank < n →
      full (LinearPlan.build cap U) = Stairs.build cap (.full J) U h from
    this _ B hle (Nat.lt_succ_self _)
  intro n
  induction n with
  | zero => exact fun _ _ hn => (Nat.not_lt_zero _ hn).elim
  | succ n ih =>
    intro U hu hn
    rw [LinearPlan.build,Stairs.build]
    dsimp only
    split
    · rfl
    · rename_i h
      let w := U.select (.full J) (lt_of_le_not_ge hu h)
      have hr := ih w.node.upper w.node.small (by
        have ht := U.rank_mono w.node.upper w.node.strict
        have hb := w.node.upper.rank_bound
        omega)
      split
      · rw [full,hr]
      · cases (U.select (.full J) (lt_of_le_not_ge hu h)).action with
        | remaining => rfl
        | solvable => rw [full,hr]

theorem full_carry (t : TopQuestion d) {B : Slice t.J} (p : LinearPlan cap B)
    (z : t.Profile t.affineRate p.last) :
    t.carry (full p) z.result.data = (t.traverse t.leaves p z).result.data := by
  induction p with
  | done | stop => rfl
  | step U w m p ih =>
    exact (congrArg (t.nextPair U w.upper w.strict.le m) (ih z)).trans
      (t.nextPair_exact _ _ _ _ (t.traverse t.leaves p z))

end GI.Quartic.Large.Linear.Engine
