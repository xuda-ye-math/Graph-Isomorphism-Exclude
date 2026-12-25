module

public import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Prefix.Restore

@[expose] public section

/-!
# Physical access to the projected grid

The faithful columns of a joint generator recover its source action
on the distinguished orbit. Each requested entry is selected in the
old numbering, read on the single parent and lifted through the joint
projection. The reverse operation is used on the terminal coset.
-/

noncomputable section

namespace GI.Quartic.TableRAM.Primitive

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open GI.Faithful GI.Tables GI.Tables.Fixed
open GI.Quartic.OrdinaryRAM.Regular.Layers

open GI.Graph.FirstPlans.Frame.Layers (packet)

variable {α : Type} {Γ : Context α} {r : Rates} {a : ℕ} {z : α → Scene r a}

namespace Scene

variable (x : Scene r a) (h : ¬ IsMulCommutative x.factor.U)

abbrev matrix := (x.project h).cells (x.cells h)
abbrev motion := (x.joint h).action.comap (x.project h).project
abbrev localReply := Pullback.reply (x.project h).base.action (x.innerResult h)

end Scene

namespace Visible

variable (v : Visible Γ z) (h : ∀ i, ¬ IsMulCommutative (z i).factor.U)

include v

theorem jointRows : Num Γ (fun i => ((z i).joint (h i)).degree) :=
  v.rows.congr fun i => (First.Direct.degree (z i).y (z i).factor (h i)).symm

theorem parentCell (u w : ∀ i, Fin ((z i).joint (h i)).degree)
    (hu : Num Γ (fun i => (u i).val)) (hw : Num Γ (fun i => (w i).val)) :
    Word Γ (fun i => Pullback.reply ((z i).parent (h i)).base.action
      ((z i).cells (h i) (u i) (w i))) := by
  let y := fun i => (z i).alignment (h i)
  have cell := Restrict.select_word
    (t := fun i => packet (z i).base (z i).act (z i).grid) v.adjusted
    (u := fun i => (y i).row (u i)) (v := fun i => (y i).row (w i))
    (hu.congr fun i => ((z i).row (h i) (u i)).symm)
    (hw.congr fun i => ((z i).row (h i) (w i)).symm)
  exact cell.congr fun i => ((z i).cell (h i) (u i) (w i)).symm

theorem jointCell (u w : ∀ i, Fin ((z i).joint (h i)).degree)
    (hu : Num Γ (fun i => (u i).val)) (hw : Num Γ (fun i => (w i).val)) :
    Word Γ (fun i => Pullback.reply ((z i).project (h i)).base.action
      ((z i).matrix (h i) (u i) (w i))) := by
  let _ : ∀ i, Group ((z i).link (h i)).J := fun i => ((z i).link (h i)).J.toGroup
  exact (v.link h).seen.pull (fun i => (z i).cells (h i) (u i) (w i)) (v.parentCell h u w hu hw)

theorem jointAction (g : ∀ i, ((z i).link (h i)).J)
    (hg : Scan.Table Γ (fun i => ((z i).project (h i)).base.action (g i))) :
    Scan.Table Γ (fun i => ((z i).motion (h i)).toPerm (g i)) := by
  let _ : ∀ i, Group ((z i).link (h i)).J := fun i => ((z i).link (h i)).J.toGroup
  exact childAction (v.sectionData h) (fun i => ((z i).project (h i)).project (g i))
    ((v.link h).seen.project g hg)

theorem finish (ans : Word Γ (fun i => (z i).localReply (h i))) :
    Word Γ (fun i => (z i).response ((z i).direct (h i))) := by
  let _ : ∀ i, Group ((z i).link (h i)).J := fun i => ((z i).link (h i)).J.toGroup
  have sent := (v.link h).seen.descend (fun i => (z i).innerResult (h i)) ans
  let b := fun i => ((z i).project (h i)).descend ((z i).innerResult (h i))
  let b' := fun i => ((z i).alignment (h i)).restore (z i).y.scope (b i)
  have full : Word Γ (fun i => Pullback.reply (z i).base.action (b' i)) :=
    sent.congr fun i => ((z i).restored_reply (h i) (b i)).symm
  exact (shrinkWord (fun i => (z i).base) b' v.size full).congr fun i =>
    congrArg (Pullback.reply (z i).base.action) ((z i).direct_output (h i)).symm

end Visible
end GI.Quartic.TableRAM.Primitive

