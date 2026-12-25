module

public import GIReduce.Bound.Enumeration.Ordinary.Cells
public import GIReduce.Bound.Enumeration.Ordinary.Model
public import GITheory.FPT.Classification
public import Isomorphism.First.Quartic.Ordinary.Residual.LayerBound
public import Isomorphism.First.Quartic.Ordinary.Residual.Funded
public import Isomorphism.First.Quartic.Ordinary.LayerLoop.Visible

@[expose] public section

/-!
# A single replay loop for all reached ordinary sites

The loop compiler consumes the exact input packet and the tape of
completed replies. Its charge is polynomial in their combined size.
Replacing this argument by the bound on the root credit changes only
the exponent, leaving the compiled block unchanged.
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

variable {cellPower : ℕ} [GI.Enumeration.Cells cellPower]

namespace GI.Quartic.OrdinaryRAM

open GI.Bound GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.Faithful.Ordinary.Frame.Enumeration.Model (plan)
open GI.Quartic.OrdinaryRAM.Regular

namespace Regular.Layers.Source.NextWide

theorem reserved {ok : Source → Prop} (h : NextWide ok) (m p : ℕ) :
    ∃ r : Routine, ∀ (a : Site) (c : Controller), c.layers = r → ok a.source →
      ∀ N, a.source.wideSize ≤ N ^ p → a.VisibleLayers m visibleFormat c N := by
  obtain ⟨r,run⟩ := visible_le h m
  refine ⟨⟨r.code,r.A,p*r.b⟩,?_⟩
  intro a c hc ha N hN
  obtain ⟨n,trace,paid⟩ := run a {c with layers := r} rfl ha (N ^ p) hN
  unfold Site.VisibleLayers
  rw [hc]
  refine ⟨n,trace,?_⟩
  change n ≤ r.A * N ^ (p*r.b)
  rw [Nat.pow_mul]
  exact paid

end Regular.Layers.Source.NextWide

namespace Components

variable (base : Raised.Plan) (k : ℕ) (find w : Monomial) (r : Tables.Rates)
    (c : ℕ → Monomial) (main : GI.CFSG.Factors)
    (get : Sources (tariff base k find w r c) k)

/-- No computation of an invocation from a string is assumed here.
The predicate only restricts the inputs on which the next-event
formula must implement the specified chronological protocol. -/
def onPath (x : Layers.Source) : Prop :=
  ∃ (d : ℕ) (hd : 5 ≤ d) (a : Invocation (install main get d hd))
    (y : Mixed.Ticket a.R (Frame.Enumeration.Model.width (tariff base k find w r c d) k)),
    a.visited y ∧ x = (a.site y).source

def loopPower := Invocation.widePower ((plan base k).domain.param+(plan base k).domain.size)

theorem loop (m : ℕ) (step : Layers.Source.NextWide (onPath base k find w r c main get)) :
    ∃ l : Routine, ∀ d (hd : 5 ≤ d) (a : Invocation (install main get d hd))
      (N : ℕ), a.credit ≤ N →
      ∀ y, a.visited y → ∀ C : Controller, C.layers = l →
        (a.site y).VisibleLayers m visibleFormat C N := by
  obtain ⟨l,run⟩ := Layers.Source.NextWide.reserved step m (loopPower base k)
  refine ⟨l,?_⟩
  intro d hd a N hN y hy C hc
  exact run (a.site y) C hc ⟨d,hd,a,y,hy,rfl⟩ N (a.wide_bound y hN)

end Components

end GI.Quartic.OrdinaryRAM
