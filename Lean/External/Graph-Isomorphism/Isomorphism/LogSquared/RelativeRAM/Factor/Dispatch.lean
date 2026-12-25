module

public import Isomorphism.LogSquared.RelativeRAM.Factor.Restore

@[expose] public section

/-! # Selecting the active branch by the aligned degree -/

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

def DispatchRuns (main : GI.CFSG) (r : Rates) : Prop :=
  ∀ {α : Type} {Γ : Formula.Context α} {p : α → Problem} {y : ∀ i, Request (p i)},
    Data Γ p y →
    ∀ active : ∀ i, 1 < (y i).degree,
    ∀ narrow : ∀ i, Tables.Fixed.Factor.ShortPower (y i).B (y i).U (p i).x.X.N,
    let z := fun i => VisibleTable.dispatch (p i).x.D (p i).x.h (p i).x.fee main (p i).he (y i)
      (p i).x.hi (y i).fixed r (p i).hd (p i).x.hk (narrow i) (active i)
    Plays Γ (fun i => (p i).x.X.log (z i)) (fun i => (p i).x.result (z i))

theorem run {main : GI.CFSG} {r : Rates} (next : DispatchRuns main r) : Runs main r := by
  intro α Γ p y h narrow
  have test : Num Γ (fun i => bit (1 < (y i).degree)) := by
    apply ((Num.const Γ 1).iteLt h.degree (Num.const Γ 1) (Num.const Γ 0)).congr
    intro i
    by_cases a : 1 < (y i).degree <;> simp [a,bit]
  apply Plays.cases test
  · let f := @Subtype.val α (fun i => 1 < (y i).degree)
    have inc : Inclusion Γ (Γ.reindex f) f := ⟨id,fun _ _ => rfl⟩
    apply Plays.congr (next (h.pull inc) (fun i => i.property) (fun i => narrow (f i)))
    all_goals intro i; simp only [VisibleTable.run,dite_eq_left i.property]; rfl
  let g := @Subtype.val α (fun i => ¬1 < (y i).degree)
  apply Plays.congr (Plays.done (h.single.reindex g))
  all_goals intro i; simp only [VisibleTable.run,dite_eq_right i.property]; rfl

end GI.LogSquared.Wide.Wire.RelativeFactorPlay
end
