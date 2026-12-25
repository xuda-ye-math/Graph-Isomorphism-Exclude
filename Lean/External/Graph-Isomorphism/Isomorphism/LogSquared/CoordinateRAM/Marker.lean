module

public import Isomorphism.LogSquared.CoordinateRAM.SelectedRead
public import GIReduce.LogSquared.Coordinates.ChosenAnswer

@[expose] public section

/-! # Read the parameter and tag of the selected trial -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic
open GI.LogSquared.Wide.Wire.RecoveryPlay
open GI.LogSquared.Models

variable {α : Type} {Γ : Formula.Context α}

open GI.LogSquared.Coordinates.Native
open GI.Vector.Coordinates.Decompose.Effective
open scoped _root_.Classical
variable {y : α → ChiefJob} (h : ChartData Γ y)

open GI.RAM.First.Quartic.Inflation.Affine


open ModelPlay

def markOf {n : ℕ} (x : Answer n) := (Format.ofTrial x.1).marker x.2

def markAt (z : ChiefJob) (a : z.D.activeSlots) (f : refineSlot z.D a = true) :=
  markOf (chosenAnswer z.D a f)

theorem observed {a : α → MatchPlay.Deck} (w : MatchPlay.Ready Γ a)
    (x : ∀ i, Answer (a i).rows.length)
    (hit : ∀ i, Models.scan (a i).rows = some (x i)) :
    Word Γ (fun i => code (x i).1.val) ∧ Word Γ (fun i => markOf (x i)) :=
  ⟨MatchPlay.chosen_parameter (y := x) w hit,MatchPlay.chosen_family (y := x) w hit⟩

include h in
theorem readTrial (a : ∀ i, (y i).D.activeSlots)
    (ha : Spectral.At Γ (fun i => (y i).D.activeRows) a)
    (f : ∀ i, refineSlot (y i).D (a i) = true) :
    Word Γ (fun i => code (chosenAnswer (y i).D (a i) (f i)).1.val) ∧
      Word Γ (fun i => markAt (y i) (a i) (f i)) := by
  have plain := fun i => ((refine_iff (y i).D (a i)).mp (f i)).1
  obtain ⟨k,t,inj,w⟩ := plainRows (layers h) a ha (fun i => (y i).main) h.scale plain
  have ob := observed w
  dsimp only [plainDeck] at ob
  exact ob (fun i => chosenAnswer (y i).D (a i) (f i))
    (fun i => chosenSome (y i).D (a i) (f i))

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
