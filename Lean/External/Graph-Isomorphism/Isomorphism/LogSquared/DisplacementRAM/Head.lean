module

public import Isomorphism.LogSquared.DisplacementRAM.Square
public import Isomorphism.LogSquared.LinearRAM.HeadCall
public import Isomorphism.First.Quartic.Ordinary.Elementary.Perfect.Grid.Split

@[expose] public section

/-! # Reading a comparison with its actual split and margin -/

noncomputable section
set_option autoImplicit false
namespace GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.ShortPerfect.Marked

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.LogSquared.Models

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM GI.RAM.Formula GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.Large.Linear GI.RAM.First.Quartic.Inflation
open GI.LogSquared.Wide.Wire GI.LogSquared.Feedback
open scoped IsMulCommutative GI.Faithful.Layer.Slice


open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.LogSquared.Wide

namespace Data

theorem head {p : α → Sweep.Port} (tables : Sweep.TablesPlay Γ p)
    {G : α → Type} [∀ i, Group (G i)] {s : α → ℕ}
    (T : ∀ i, Numbered (p i).d (s i) (G i))
    (S : ∀ i, Table.Local.Split (T i))
    (layout : GI.Quartic.OrdinaryRAM.TableLocal.Given Γ T S)
    (I : ∀ i, GI.Tables.Input (G i))
    (call : ∀ i, (p i).Program (GI.Tables.Answer (G i)))
    (seen : ∀ i, ∃ (bound : (I i).measure (T i) ≤ (p i).N)
      (margin : Labels.Margin (S i) (p i).F (p i).c (p i).w (p i).u (p i).N),
      call i = ((p i).tables (S i) (I i) bound margin).body)
    (hw : Word Γ (fun i => ((I i).packet (T i)).encode)) :
    Plays Γ (fun i => (p i).log (call i))
      (fun i => Solvable.reply (T i).action ((p i).output (call i))) := by
  choose bound margin eq using seen
  apply (tables id ⟨id,fun _ _ => rfl⟩ T S I bound margin layout hw).congr
  · exact fun i => congrArg (p i).log (eq i).symm
  exact fun i => congrArg (fun a => Solvable.reply (T i).action ((p i).output a)) (eq i).symm

end Data

end GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.ShortPerfect.Marked
end
