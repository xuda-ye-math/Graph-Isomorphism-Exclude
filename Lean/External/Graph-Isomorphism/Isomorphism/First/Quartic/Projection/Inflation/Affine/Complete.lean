module

public import Isomorphism.First.Quartic.Projection.Inflation.Affine.Assemble
public import GIMachine.Quartic.Affine.Twisted.Complete

@[expose] public section

/-!
# The affine service with all algebraic decisions internal

The complete selector includes the finite-field norm calculation.
Two semantic descriptions of the same visible input have the same
ordered reply. This follows from determinism of the compiled block
and does not rely on uniqueness of subgroup generating lists.
-/

noncomputable section

namespace GI.RAM.QuarticProjection.Inflation.Affine

open GI.Vector.Affine GI.RAM.First.Quartic.Inflation.Affine
open GI.RAM.First.Quartic.Inflation.Affine.Descent
open GI.RAM.Quartic Formula

variable {i k b : ℕ} (L : ∀ d, LinearSolver d i) (s : Nonprincipal.Semantic i)
    (hL : ∀ d, (L d).Priced b) (hp : LinearRoutine L) (hs : s.backend.routine)

theorem selects : Selects (policy L s) := policy_selects L s Nonunit.twisted

def complete (hL : ∀ d, (L d).Priced b) (hp : LinearRoutine L) (hs : s.backend.routine) :
    Linear.VectorLeaf k i (fun d => (policy L s d).solver) (policy_priced L s hL) :=
  assembled L s hL hp hs Nonunit.twisted

private theorem agreement {p : Program} {r : State} {x y z : Bits} {u v : ℕ}
    (h : RunsTo p (r.set 0 x) (r.set 0 y) u)
    (g : RunsTo p (r.set 0 x) (r.set 0 z) v) : y = z := by
  obtain ⟨_,a,_⟩ := h
  obtain ⟨_,b,_⟩ := g
  have eq := congrArg (fun t : State => t.reg 0) (a.halts.unique b.halts).2
  simpa only [State.set_here] using eq

theorem same_cut (x y : Positive i) (he : x.input = y.input) :
    x.tag (x.M.select x.hn) = y.tag (y.M.select y.hn) := by
  let e : Bool → Positive i := fun z => if z then x else y
  have h := selector_word Nonunit.twisted e (First.Restrict.input fun z => (e z).input)
  obtain ⟨p,A,b,run⟩ := First.Restrict.single_program h
  let r := State.initial []
  have hr : First.high 1 r := fun j _ => by simp [r,State.initial]
  have a := run 1 true r hr
  have b := run 1 false r hr
  simp only [e,↓reduceIte,Bool.false_eq_true] at a b
  rw [he] at a
  exact agreement a b

include hp hs in
theorem same_reply (x y : Valid i) (hd : x.d = y.d) (he : x.input = y.input) :
    x.output (policy L s) (policy_priced L s hL) =
      y.output (policy L s) (policy_priced L s hL) := by
  obtain ⟨p,A,b,run⟩ := uniform (k := 0) L s hL hp hs Nonunit.twisted
  let r := (State.initial []).set 26 (Codec.nat.put x.d)
  have hr : Clean 0 r := by
    intro j hj
    simp [r,State.initial,show j ≠ 26 by omega]
  have hx : r.reg 26 = Codec.nat.put x.d := State.set_here ..
  have hy : r.reg 26 = Codec.nat.put y.d := hx.trans (congrArg _ hd)
  have a := run x r hx hr
  have b := run y r hy hr
  rw [he] at a
  exact agreement a b

end GI.RAM.QuarticProjection.Inflation.Affine
