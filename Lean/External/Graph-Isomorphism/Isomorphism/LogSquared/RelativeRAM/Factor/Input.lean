module

public import Isomorphism.LogSquared.RelativeRAM.Series.Merge
public import Isomorphism.LogSquared.FactorRAM.Packet

@[expose] public section

/-! # A common nonabelian job for a primitive piece and a chief-series visit -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4500
set_option maxHeartbeats 820000
namespace GI.LogSquared.Wide.Wire.RelativeFactorPlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Quartic.Inflation
open GI.RAM.Quartic GI.RAM.Quartic.Focus GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.LogSquared.Feedback GI.LogSquared.Wide.Focused

open GI.Tables GI.Tables.Fixed GI.Faithful.Ordinary.Table.Local
open GI.Vector.Homogeneous.Terminal

open GI.LogSquared.Wide.Wire.RelativeRun GI.ChiefStep Factors.FirstLayer
open GI.RAM.Quartic.Aligned.Common
open GI.Graph.FirstPlans.Frame.Layers (packet columns)
open GI.Quartic.OrdinaryRAM (Call)

variable {α : Type} {Γ : Formula.Context α}

open GI.LogSquared.Wide.Wire.RelativeCascade (allowance capacity)

structure RelativeJob (x : Fiber) extends Tables.Fixed.Job x.s x.H where
  fixed : (x.μ.comp x.D.embed).ker ≤ B
  legal : x.Legal source c

instance {x : Fiber} : CoeOut (RelativeJob x) (Tables.Fixed.Job x.s x.H) := ⟨RelativeJob.toJob⟩

abbrev Request (u : Problem) := RelativeJob u.x

structure Data (Γ : Formula.Context α) (p : α → Problem) (y : ∀ i, Request (p i)) : Prop where
  origin : Known Γ p
  source : Word Γ (fun i => (packet (p i).x.D.base (y i).source (y i).c).encode)
  low : PermList Γ (fun i => (y i).factor.lower.map (p i).x.D.base.action)
  high : PermList Γ (fun i => (y i).factor.upper.map (p i).x.D.base.action)
  row : Num Γ (fun i => (y i).a.val)
  shift : Scan.Table Γ (fun i => (p i).x.D.base.action (y i).u)
  chosen : ∀ i, RelativeCascade.Selected (p i).x.D.base (y i).layer.action (y i).a (y i).u
  bound : ∀ i, (y i).n ≤ allowance (p i).x ^ 4

variable {p : α → Problem} {main : GI.CFSG} {r : Rates}
    {y : ∀ i, Request (p i)}

theorem Data.pull (h : Data Γ p y) {β : Type} {Δ : Formula.Context β} {e : β → α}
    (inc : Inclusion Γ Δ e) : Data Δ (fun i => p (e i)) (fun i => y (e i)) :=
  ⟨h.origin.pull inc,h.source.weaken inc,Word.weaken h.low inc,Word.weaken h.high inc,
    h.row.weaken inc,Word.weaken h.shift inc,fun i => h.chosen (e i),fun i => h.bound (e i)⟩

def Runs (main : GI.CFSG) (r : Rates) : Prop :=
  ∀ {α : Type} {Γ : Formula.Context α} {p : α → Problem} {y : ∀ i, Request (p i)},
    Data Γ p y →
    ∀ narrow : ∀ i, Tables.Fixed.Factor.ShortPower (y i).B (y i).U (p i).x.X.N,
    let z := fun i => VisibleTable.run (p i).x.D (p i).x.h (p i).x.fee main (p i).he (y i)
      (p i).x.hi (y i).fixed r (p i).hd (p i).x.hk (narrow i)
    Plays Γ (fun i => (p i).x.X.log (z i)) (fun i => (p i).x.result (z i))

end GI.LogSquared.Wide.Wire.RelativeFactorPlay
end
