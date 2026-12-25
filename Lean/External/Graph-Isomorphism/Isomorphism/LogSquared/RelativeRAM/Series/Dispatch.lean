module

public import Isomorphism.LogSquared.RelativeRAM.Series.Turns

@[expose] public section

/-! # Selecting the last layer by the empty series field -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4500
set_option maxHeartbeats 820000
namespace GI.LogSquared.Wide.Wire.RelativeCascade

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

variable {p : α → Problem} {main : GI.CFSG} {r : Rates}

abbrev Routines (main : GI.CFSG) (r : Rates) :=
  ∀ (x : Fiber) (he : max GI.LogSquared.Models.orderPower 32 ≤ x.X.w+1)
    (hd : 5 ≤ x.X.d), Turns (x := x) main he r hd

variable (t : Routines main r)

def policy : Policy main r := fun x he hd => (t x he hd).schedule

def SectionRuns : Prop :=
  ∀ {β : Type} {Δ : Formula.Context β} {q : β → Problem}, Known Δ q →
    ∀ v : ∀ i, Section (q i).x, Word Δ (fun i => (v i).node.input) →
    Plays Δ (fun i => Stack.script ((t (q i).x (q i).he (q i).hd).calls (v i)))
      (fun i => (q i).x.result ((v i).node.solve main (q i).he r (q i).hd))

theorem dispatch (play : SectionRuns t) : LayerRuns (policy t) := by
  intro β Δ q k u hw
  have read := Fields.split (w := fun i => (u i).series) (tail := fun i => (u i).table.encode) hw
  have test : Num Δ (fun i => bit ((u i).series = [])) := by
    apply (read.1.length.iteEq (Num.const _ 0) (Num.const _ 1) (Num.const _ 0)).congr
    intro i
    simp only [List.length_eq_zero_iff]
    by_cases h : (u i).series = []
    · rw [ite_eq_left h,bit_true h]
    · rw [ite_eq_right h,bit_false h]
  apply Plays.cases (P := fun i => (u i).series = []) test
  · let f := @Subtype.val β (fun i => (u i).series = [])
    have inc : Inclusion Δ (Δ.reindex f) f := ⟨id,fun _ _ => rfl⟩
    have endRun := terminal (fun i => (u (f i)).ρ) (fun i => (u (f i)).M)
      (read.2.reindex f) (k.coords.pull inc) (k.wire.pull inc)
    apply Plays.congr endRun
    · intro i
      simp only [policy,Turns.schedule,dite_eq_left i.property,Node.last _ _ _ _ _ i.property]
      rfl
    intro i
    rw [Node.last _ _ _ _ _ i.property]
  let f := @Subtype.val β (fun i => (u i).series ≠ [])
  have inc : Inclusion Δ (Δ.reindex f) f := ⟨id,fun _ _ => rfl⟩
  have active := play (k.pull inc) (fun i => (u (f i)).head i.property)
    ((hw.reindex f).congr fun i => congrArg Node.input ((u (f i)).head_node i.property).symm)
  apply Plays.congr active
  · intro i
    simp only [policy,Turns.schedule,dite_eq_right i.property]
    rfl
  intro i
  dsimp only [f]
  rw [Node.head_node]

theorem of_sections (play : SectionRuns t) : LinearRuns main r :=
  linear (policy t) (dispatch t play)

end GI.LogSquared.Wide.Wire.RelativeCascade
end
