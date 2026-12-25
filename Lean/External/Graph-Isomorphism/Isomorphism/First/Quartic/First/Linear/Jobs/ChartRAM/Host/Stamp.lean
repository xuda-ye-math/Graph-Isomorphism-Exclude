module

public import GIReduce.Bound.Enumeration.Ordinary.Actions
public import Isomorphism.First.Quartic.First.Linear.Jobs.ChartRAM.Host.Dispatch

@[expose] public section

/-!
# Transport of the visible posting through a ledger equality

The two installed routes differ in the way the parent mass is named.
The posting is independent of this choice once the two controllers
are identified.
-/

noncomputable section

namespace GI.Quartic.Large.Linear.Jobs.ChartRAM

open GI.RAM GI.RAM.First GI.RAM.Formula GI.RAM.First.Image GI.Faithful
open GI.Abelian.Preliminary GI.Service GI.Abelian.Heavy.Compute.Central

open GI.RAM.ShortRead.Pullback GI.Quartic.OrdinaryRAM.Regular.Layers

open GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.Tasks GI.Height GI.Quartic.Large.Linear.Engine
open GI.Faithful.Ordinary.Frame.Enumeration
open GI.Quartic.OrdinaryRAM

open GI.Quartic.OrdinaryRAM.Regular

variable {r : Tables.Rates} (T : ∀ d, 5 ≤ d → Tables.Reduction r d)

namespace Site

variable (y : Site)

abbrev Controller (m : ℕ) := y.x.C.pairedHandlers y.x.r y.x.M y.x.q y.gate y.go m
  (work y.a.t y.a.j) (calls y.a.t y.a.j)

theorem postedAt (ok : y.Uses T) {m : ℕ} (u : y.Controller m)
    (hm : m = total y.v) (hu : HEq u y.handlers) :
    Posted T y.a.hd y.A y.P y.a.f y.node y.x.X.word (chartReply y.x.C)
      (u.body.bind fun a => .done (y.x.C.packed a)) (u.visits y.a.f) := by
  subst m
  rw [eq_of_heq hu]
  exact (y.posted T ok).finish (chartReply y.x.C) y.x.C.packed

end Site
end GI.Quartic.Large.Linear.Jobs.ChartRAM
