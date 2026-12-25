module

public import Isomorphism.LogSquared.RelativeRAM.Table.Piece

@[expose] public section

/-! # Splitting the primitive program by its computed commutator test -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4500
set_option maxHeartbeats 820000
namespace GI.LogSquared.Wide.Wire.RelativeRun

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Quartic.Inflation
open GI.RAM.Quartic GI.RAM.Quartic.Focus GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.LogSquared.Feedback GI.LogSquared.Wide.Focused

open GI.Tables GI.Tables.Fixed GI.Faithful.Ordinary.Table.Local
open GI.Vector.Homogeneous.Terminal

open GI.Graph.FirstPlans.Frame.Layers (columns)
open Factors.FirstLayer
variable {α : Type} {Γ : Formula.Context α} {p : α → Problem}
    {main : GI.CFSG} {r : Rates}

namespace Problem
variable (u : Problem) (main : GI.CFSG) (r : Rates)

abbrev linear (a : u.abelian) :=
  VisibleTable.affine u.x.D u.x.h u.x.fee u.ρ u.hp u.x.hi u.hf main u.he r u.hd u.x.hk u.hn u.M
    a (Series.image u.x.D u.ρ).chain

abbrev simple (a : ¬u.abelian) :=
  VisibleTable.direct u.x.D u.x.h u.x.fee u.ρ u.hp u.x.hi u.hf main u.he r u.hd u.x.hk u.hn u.M a

theorem yes (a : u.abelian) :
    u.solve main r = .charge u.x.fee (u.linear main r a) := by
  unfold solve VisibleTable.primitive
  rw [dite_eq_left a]

theorem no (a : ¬u.abelian) :
    u.solve main r = .charge u.x.fee (u.simple main r a) := by
  unfold solve VisibleTable.primitive
  rw [dite_eq_right a]

end Problem

def LinearRuns (main : GI.CFSG) (r : Rates) : Prop :=
  ∀ {α : Type} {Γ : Formula.Context α} {p : α → Problem}, Known Γ p →
    ∀ a : ∀ i, (p i).abelian,
    Plays Γ (fun i => (p i).x.X.log ((p i).linear main r (a i)))
      (fun i => (p i).x.result ((p i).linear main r (a i)))

def SimpleRuns (main : GI.CFSG) (r : Rates) : Prop :=
  ∀ {α : Type} {Γ : Formula.Context α} {p : α → Problem}, Known Γ p →
    ∀ a : ∀ i, ¬(p i).abelian,
    Plays Γ (fun i => (p i).x.X.log ((p i).simple main r (a i)))
      (fun i => (p i).x.result ((p i).simple main r (a i)))

theorem primitive_of_cases (linear : LinearRuns main r) (simple : SimpleRuns main r) :
    PrimitiveRuns main r := by
  intro α Γ p k
  apply Plays.cases (P := fun i => (p i).abelian) k.test
  · let f := @Subtype.val α (fun i => (p i).abelian)
    have inc : Inclusion Γ (Γ.reindex f) f := ⟨id,fun _ _ => rfl⟩
    apply Plays.congr (linear (k.pull inc) (fun i => i.property))
    · intro i
      rw [Problem.yes _ _ _ i.property]
      rfl
    intro i
    rw [Problem.yes _ _ _ i.property]
    rfl
  let f := @Subtype.val α (fun i => ¬(p i).abelian)
  have inc : Inclusion Γ (Γ.reindex f) f := ⟨id,fun _ _ => rfl⟩
  apply Plays.congr (simple (k.pull inc) (fun i => i.property))
  · intro i
    rw [Problem.no _ _ _ i.property]
    rfl
  intro i
  rw [Problem.no _ _ _ i.property]
  rfl

theorem cells_of_cases (linear : LinearRuns main r) (simple : SimpleRuns main r) :
    CellRuns main r :=
  cells_of_primitive (primitive_of_cases linear simple)

end GI.LogSquared.Wide.Wire.RelativeRun
end
