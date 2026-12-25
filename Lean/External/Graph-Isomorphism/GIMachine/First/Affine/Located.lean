module

public import GIMachine.First.Affine.Engine

@[expose] public section

/-!
# Recoverability of the coordinate chart of each retained column

The locator is fixed for the entire iteration. After a base change no
columns remain. Otherwise the new head carries precisely the locator
output for its recorded upper endpoint. This justifies storing only
the base and upper node generators in the final profile.
-/

namespace GI.RAM.First.Affine

open GI.Tables GI.Tables.Fixed GI.Tables.Fixed.Radical

variable {d a k : ℕ} {x : ImageTask d k} (D : Joint.Locator d a 0)

def Located (z : Radical.State x a) : Prop :=
  ∀ c ∈ z.columns, c = (Column.locate D c.step).1

theorem reset_located (B : Node x) [Group.IsSolvable B.group] :
    Located D (Radical.State.reset B a) :=
  fun _ h => False.elim (List.not_mem_nil h)

theorem advance_located (z : Radical.State x a) (h : z.base.group < z.current.group)
    (hz : Located D z) : Located D (z.advance D h).1.val := by
  dsimp only [Radical.State.advance]
  split
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hmem
    · rfl
    · exact hz c hmem
  · exact fun _ h => False.elim (List.not_mem_nil h)

theorem finish_located (n : ℕ) (z : Radical.State x a) (h : z.weight < n)
    (hz : Located D z) : Located D (Radical.State.finish D n z h).1.toState := by
  induction n generalizing z with
  | zero => omega
  | succ n ih =>
    rw [Radical.State.finish]
    split
    · exact hz
    · exact ih _ _ (advance_located D z _ hz)

theorem result_located (r : Rates) (aut : ∀ d, 5 ≤ d → Simple.ExceptionalAut.{0} d a)
    (hd : 5 ≤ d) (x : ImageTask d 10) :
    Located (locator r aut hd) (result r aut hd x).toState :=
  finish_located _ _ _ (Radical.State.initial x a).length
    (fun _ h => False.elim (List.not_mem_nil h))

end GI.RAM.First.Affine
