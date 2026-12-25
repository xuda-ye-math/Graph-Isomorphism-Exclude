module

public import Isomorphism.LogSquared.LocalRAM.CoverOrbits

@[expose] public section

/-! # Computing the prescribed anchor using the visible generators -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire

open GI.RAM GI.RAM.Formula GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Quartic.OrdinaryRAM.Regular.Layers renaming Input → StageInput

namespace Bilateral

open GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open GI.Quartic.OrdinaryRAM.Regular.Rows
open GI.LogSquared.Feedback

open GI.Quartic.OrdinaryRAM
open GI.RAM.Quartic.Aligned.Common

variable {α : Type} {Γ : Formula.Context α} {x : α → Row}

open GI.Quartic.OrdinaryRAM.Regular
open GI.Tables

namespace Visible

variable (v : Visible Γ x)
include v

theorem cover {n : α → ℕ} (a : ∀ i, RightAction (x i).u.j.cover.group (Fin (n i)))
    (hn : Num Γ n)
    (act : ∀ {β : Type} {Δ : Context β} {e : β → α}, Inclusion Γ Δ e →
      ∀ g : ∀ i, (x (e i)).u.j.cover.group, Scan.Table Δ (fun i => (g i).val) →
      Scan.Table Δ (fun i => (a (e i)).toPerm (g i))) :
    Orbits.Known Γ (fun i => Thin.wholeSystem (j := (x i).u.j) (a i)) := by
  refine ⟨v.screen.data.size,hn,?_,?_⟩
  · apply Word.congr v.screen.data.generators
    intro i
    change _ = (Codec.permutation _).list.put
      ((x i).u.j.cover.generators.map (Thin.coverView (x i).u.j).act)
    rw [Thin.cover_act]
    rfl
  intro β Δ e inc g hg
  apply act inc g
  apply Word.congr hg
  intro i
  change (Codec.permutation _).put ((Thin.coverView (x (e i)).u.j).act (g i)) = _
  rw [Thin.cover_act]
  rfl

theorem positionSystem (b : Bool) :
    Orbits.Known Γ (fun i => Thin.slots (x i).u.F b) := by
  apply v.cover (fun i => Marks.positions (x i).u.F b)
    (RowMarks.count v.screen.data (fun i => (v.screen.valid i).2) heightOperations b)
  intro β Δ e inc g hg
  have w := v.weaken inc
  apply Word.congr (RowMarks.positions w.screen.data (fun i => (w.screen.valid i).2)
    heightOperations g hg b)
  intro i
  simp only [Marks.positions,RightAction.toPerm_ofPerm]

theorem anchor (b : Bool) (a : ∀ i, (x i).u.F.Active b)
    (ha : Num Γ (fun i => ((x i).u.F.positionNumber b (a i)).val)) :
    Num Γ (fun i => ((x i).u.F.positionNumber b (Marks.anchor (x i).u.F b (a i))).val) := by
  have sys := v.positionSystem b
  have label := sys.parent (fun i => (x i).u.F.positionNumber b (a i)) ha
  apply (sys.child (fun i => Marks.label (x i).u.F b (a i)) label).congr
  intro i
  rw [Marks.anchor,Equiv.apply_symm_apply]
  rfl

end Visible

end Bilateral
end GI.LogSquared.Wide.Wire
end
