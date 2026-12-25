module

public import Isomorphism.LogSquared.MatchRAM.Ordered

@[expose] public section

/-! # Extracting the computed parameter and the computed family tag -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.MatchPlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.RAM.Quartic
open GI.LogSquared.Models

variable {α : Type} {Γ : Formula.Context α}

open GI.LogSquared.Wide.Wire.ModelPlay

variable {a : α → Deck} {y : ∀ i, Answer (a i).rows.length}

theorem chosen_parameter (w : Ready Γ a)
    (h : ∀ i, Models.scan (a i).rows = some (y i)) :
    Word Γ (fun i => code (y i).1.val) := by
  have e (i) : (fields (a i)).find? (hit (a i)) = some (y i).1 := by
    rw [first_parameter,h i]
    rfl
  obtain ⟨j,hj,e⟩ := find_some (l := fun i => fields (a i)) (q := fun i => hit (a i))
    (ModelPlay.trials w.rows.count).count (field_tests w) e
  exact ((ModelPlay.trials w.rows.count).get j hj).congr
    fun i => congrArg (fun z : Trial (a i).rows.length => code z.val) (e i)

theorem chosen_family (w : Ready Γ a)
    (h : ∀ i, Models.scan (a i).rows = some (y i)) :
    Word Γ (fun i => (Format.ofTrial (y i).1).marker (y i).2) := by
  have g := parse (b := fun i => (y i).1.val) (chosen_parameter (y := y) w h)
  apply selected_tag (j := fun i => (y i).1) (t := fun i => (y i).2) w g
  intro i
  rw [selected_eq]
  exact Models.selected (h i)

def answerCode {n : ℕ} (z : Answer n) : Bits :=
  code z.1.val ++ (Format.ofTrial z.1).marker z.2

def resultCode {n : ℕ} (z : Option (Answer n)) : Bits :=
  match z with
  | none => []
  | some g => true :: answerCode g

end GI.LogSquared.Wide.Wire.MatchPlay
end
