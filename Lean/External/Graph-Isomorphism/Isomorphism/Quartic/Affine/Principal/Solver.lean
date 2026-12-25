module

public import Isomorphism.Quartic.Affine.Principal.Ending
public import GIReduce.Vector.Affine.Induced.Power

@[expose] public section

/-!
# A linear solver with an ordered terminal procedure

The restriction search contributes its actual scan, round, step and
listing counts. The remaining requests are charged by the ordered
terminal procedure supplied with the solver.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Principal

open Formula Image GI.Faithful GI.Vector.Affine
open GI.Tables GI.Faithful.Inflated

namespace Ending

variable {a i b : ℕ} (T : Ending a i)
    (H : ∀ d, GI.Simple.ExceptionalAut.{0} d a)

def solver (d : ℕ) : LinearSolver d i where
  run := by
    intro _ N _ _ _ _ M h hn hs v w
    let t := M.chain (H d) (d+2+Nat.clog 2 N) hs hn
    let y := T.finish h t.result v w hs
    exact ⟨y.answer,y.exact,t.scans+t.rounds+t.steps+t.listed+y.charge⟩

theorem priced (ht : T.Priced b) (d : ℕ) :
    (T.solver H d).Priced (max Price.buildPower b + 1) := by
  intro p N _ P _ _ M h hn hs v w
  let t := M.chain (H d) (d+2+Nat.clog 2 N) hs hn
  have hr := t.length.trans (Nat.mul_le_mul_right _ t.bound)
  have hx : t.scans + t.rounds + t.steps + t.listed ≤
      Frame.buildCost d M.dimension (Fintype.card P) :=
    Nat.add_le_add (Nat.add_le_add (Nat.add_le_add t.bound hr)
      (t.work.trans (Nat.mul_le_mul_right _ hr)))
      (t.limit.trans (Nat.mul_le_mul_right _ t.bound))
  exact Size.plus (Price.base_two (d := d) h.large)
    (hx.trans (Price.build h)) (ht h t.result v w hs)

end Ending
end GI.RAM.First.Quartic.Inflation.Affine.Principal
