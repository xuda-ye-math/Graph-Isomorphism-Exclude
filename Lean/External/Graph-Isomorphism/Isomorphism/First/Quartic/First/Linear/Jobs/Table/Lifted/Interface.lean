module

public import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Protocol
public import GIReduce.Vector.Homogeneous.Enumeration.Pack
public import GITheory.Bound.Enumeration.Scale

@[expose] public section

/-!
# Tables with a visible quotient at a smaller class parameter

The true parameter is `d`. The full cover acts on `s` points and
carries the label `d+s`. The latter label is needed for the type of
the numbered presentation alone. Only the true work scale is available
as a unary runtime input.
-/

noncomputable section

namespace GI.Quartic.TableRAM.Lifted

open GI.RAM GI.RAM.Formula GI.Faithful GI.Tables
open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Vector.Homogeneous.Terminal

abbrev rates (_d : ℕ) := Row.Enumeration.internalRates (Row.seed 0) Row.Enumeration.familyExponent

structure Instance where
  d : ℕ
  s : ℕ
  main : GI.CFSG.Factors
  hd : 5 ≤ d
  G : Type
  L : Type
  [group : Group G]
  [image : Group L]
  R : Numbered (d+s) s G
  t : Tables.Input G
  μ : G →* L
  hg : GammaHat d L
  hv : Visible μ t
  f : ∀ q : (rates d).Request R t, q.val.Reply
  script : (rates d).Request R t → Script

attribute [instance] Instance.group Instance.image

namespace Instance

variable (x : Instance)

abbrev session : Session where
  d := x.d+x.s
  s := x.s
  G := x.G
  R := x.R
  t := x.t
  r := rates x.d
  f := x.f
  script := x.script

abbrev plan : x.session.Plan :=
  Row.Enumeration.program (Row.Enumeration.service (Row.seed 0) x.hd x.main.aut) x.R x.t x.hd
    (Nat.le_add_right x.d x.s) x.hg x.hv

end Instance

def ComputesAt (work : ℕ → ℕ) : Prop :=
  ∀ {α : Type} {Γ : Context α} (x : α → Instance),
    Num Γ (fun i => (x i).d) → Num Γ (fun i => work (x i).d) →
    Word Γ (fun i => (x i).session.input) →
    (∀ i, (x i).session.valid (x i).plan) →
    Handles Γ (fun i => (x i).session) (fun i => (x i).session.used (x i).plan) →
    Executes Γ (fun i => (x i).session) (fun i => (x i).plan)

abbrev Computes := ComputesAt GI.Enumeration.workScale

end GI.Quartic.TableRAM.Lifted
