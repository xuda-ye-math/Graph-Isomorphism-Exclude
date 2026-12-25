module

public import Isomorphism.LogSquared.RelativeRAM.Factor.Chart

@[expose] public section

/-! # Reducing ordinary cell replay to the two concrete multirow scripts -/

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

def ChildRuns (main : GI.CFSG) : Prop :=
  ∀ {α : Type} {Γ : Formula.Context α} {p : α → Problem} {y : ∀ i, Request (p i)},
    Data Γ p y →
    (∀ i, 1 < (y i).degree) →
    (∀ i, Tables.Fixed.Factor.ShortPower (y i).B (y i).U (p i).x.X.N) →
    ∀ ha : ∀ i, ¬Work.letters (p i) (y i),
    let z := fun i => Work.child (p i) (y i) main (ha i)
    Plays Γ (fun i => (p i).x.X.log (z i))
      (fun i => (Work.inner (p i) (y i)).result (z i))

def LetterRuns (r : Rates) : Prop :=
  ∀ {α : Type} {Γ : Formula.Context α} {p : α → Problem} {y : ∀ i, Request (p i)},
    Data Γ p y →
    ∀ active : ∀ i, 1 < (y i).degree,
    ∀ narrow : ∀ i, Tables.Fixed.Factor.ShortPower (y i).B (y i).U (p i).x.X.N,
    ∀ c : ∀ i, Work.Chart (p i) (y i),
    let z := fun i => Work.marked (p i) (y i) r (active i) (narrow i) (c i)
    Plays Γ (fun i => (p i).x.X.log (z i)) (fun i => (p i).x.result (z i))

variable {main : GI.CFSG} {r : Rates}

theorem branches (child : ChildRuns main) (letters : LetterRuns r) :
    DispatchRuns main r := by
  intro α Γ p y h active narrow
  apply Plays.cases (P := fun i => ¬Work.letters (p i) (y i)) h.other
  · let f := @Subtype.val α (fun i => ¬Work.letters (p i) (y i))
    have inc : Inclusion Γ (Γ.reindex f) f := ⟨id,fun _ _ => rfl⟩
    have k := h.pull inc
    have step := child k (fun i => active (f i)) (fun i => narrow (f i)) (fun i => i.property)
    apply Plays.congr (k.merge main (fun i => i.property) step)
    · intro i
      exact congrArg (p (f i)).x.X.log
        (Work.negative _ _ main r (active (f i)) (narrow (f i)) i.property).symm
    intro i
    exact congrArg (p (f i)).x.result
      (Work.negative _ _ main r (active (f i)) (narrow (f i)) i.property).symm
  let f := @Subtype.val α (fun i => ¬¬Work.letters (p i) (y i))
  have inc : Inclusion Γ (Γ.reindex f) f := ⟨id,fun _ _ => rfl⟩
  let c := fun i => Classical.choice (Work.chart (p (f i)) (y (f i)) (not_not.mp i.property))
  apply Plays.congr (letters (h.pull inc) (fun i => active (f i)) (fun i => narrow (f i)) c)
  · intro i
    exact congrArg (p (f i)).x.X.log
      (Work.positive _ _ main r (active (f i)) (narrow (f i)) (c i)).symm
  intro i
  exact congrArg (p (f i)).x.result
    (Work.positive _ _ main r (active (f i)) (narrow (f i)) (c i)).symm

theorem cell_runs (child : ChildRuns main) (letters : LetterRuns r) : CellRuns main r :=
  cells (run (branches child letters))

end GI.LogSquared.Wide.Wire.RelativeFactorPlay
end
