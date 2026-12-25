module

public import Isomorphism.First.Alternative.Link
public import Isomorphism.Structural
public import GIReduce.Bound.Window.Actual.Passes

@[expose] public section

/-!
# Substituting the verified full-window driver

Only the numerical budget uses the existential string exponent.
The driver, its output and the charge passed to the compact routine
use the fixed solver and the cost of its actual execution trace.
-/

namespace GI.Graph.FirstPlans.Alternative

open GI.Bound GI.Tables GI.Faithful GI.RAM
open GI.Faithful.Window

variable (M : Strategy) (e : ℕ)

def drivers (d : ℕ) (hd : 5 ≤ d) : Driver (layout d) (fun x => x.Reply) :=
  Actual.driver (M.services d hd) Bridge.algorithm e

noncomputable def intersectionWork : Monomial :=
  ⟨Actual.power M.params fullCost e, M.params.b⟩

theorem correct (d : ℕ) (hd : 5 ≤ d) (x : Faithful.Input d) :
    x.Good ((drivers M e d hd).solve x).answer :=
  Actual.correct _ _ e (M.serviceCorrect d hd) Bridge.correct x

theorem branches (d : ℕ) (hd : 5 ≤ d) (x : Faithful.Input d) :
    ((drivers M e d hd).solve x).tree.Branches (Scales.mk d).P
      M.params.price.calls.param M.params.price.calls.size :=
  Actual.branches _ _ e hd (M.serviceCorrect d hd) (M.servicePrice d hd) fullPrice x

theorem cost (d : ℕ) (hd : 5 ≤ d) (x : Faithful.Input d) :
    ((drivers M e d hd).solve x).tree.cost ≤
      Budget 1 (intersectionWork M e).param (intersectionWork M e).size x.degree d :=
  Actual.cost _ _ e hd (M.serviceCorrect d hd) (M.servicePrice d hd) fullPrice x

theorem small (d : ℕ) (hd : 5 ≤ d) (x : Faithful.Input d)
    (hs : x.degree ≤ 1 ∨ x.degree + 2 ≤ (Scales.mk d).P) :
    let y := (drivers M e d hd).solve x
    (y.answer, y.tree.cost) = Window.apply Bridge.algorithm e x :=
  Actual.solve_small _ _ _ x hs

variable {ctx inner : Interface} (caller : Caller ctx inner M.tables)

/-- The table program and the compact routine share only the fixed port.
All other registers and memory are restored on each return. -/
noncomputable def window (program : Program) (C b : ℕ)
    (run : ∀ d (hd : 5 ≤ d) (x : Faithful.Input d),
      let y := (drivers M e d hd).solve x
      ∀ s, inner.prepared d s → s.reg inner.slot = x.payload.encode →
        RunsTo program s (s.set inner.slot (x.encodeReply y.answer))
          (C * (x.degree + 2 + d + y.tree.cost)^b)) :
    PayloadImplementation ctx :=
  of_driver caller M.tableCorrect M.tablePrice (intersectionWork M e)
    (drivers M e) (correct M e) (cost M e) program C b run

end GI.Graph.FirstPlans.Alternative
