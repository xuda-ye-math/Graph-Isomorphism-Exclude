module

public import Isomorphism.LogSquared.CoordinateRAM.Columns

@[expose] public section

/-! # Reading the physical transporter from the paired columns -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic
open GI.LogSquared.Wide.Wire.RecoveryPlay
open GI.LogSquared.Models

variable {α : Type} {Γ : Formula.Context α}


open GI.Tables

section
variable (y : ChiefJob) (i j : Index y)

abbrev lift := Align.onList y.N.gens (action y) i j

theorem lift_none : lift y i j = Option.none ↔ mover y i j = Option.none :=
  Option.map_eq_none_iff

theorem rep {g : y.N.G} (h : mover y i j = some g) :
    Solvable.representative (lift y i j) = g := by
  change Solvable.representative ((mover y i j).map _) = _
  rw [h]
  rfl

end
variable {y : α → ChiefJob}
    (h : ChartData Γ y) (l : Columns Γ y)
    (i j : ∀ b, Index (y b))
    (hi : Num Γ (fun b => (i b).val)) (hj : Num Γ (fun b => (j b).val))

include h l hi hj

theorem transporterWord :
    Word Γ (fun b => Solvable.reply (y b).act (lift (y b) (i b) (j b))) := by
  let ps := fun b => (y b).N.gens.map ((y b).act.prod (action (y b)).toPerm)
  have hp : Scan.Batch Γ ps := Direct.Extension.paired (fun b => (y b).N.gens)
    (fun b => (y b).act) (fun b => (action (y b)).toPerm) h.data.degree l.count h.data.perms l.gens
  have header : Word Γ (fun b => Request.header (ps b)) :=
    h.data.degree.put.append (l.count.put.append hp)
  have req : Word Γ (fun b => Align.request (ps b) (i b) (j b)) :=
    header.append ((hi.add (Num.const _ 1)).put.append (hj.add (Num.const _ 1)).put)
  apply (Align.transport_word (ps := ps) (i := i) (j := j) req).congr
  intro b
  unfold Align.reply
  exact congrArg (Payload.cosetCodec _).option.put
    (Align.onList_project (y b).N.gens (action (y b)) (i b) (j b) (y b).act)

theorem noMover : Num Γ (fun b => bit (mover (y b) (i b) (j b) = none)) :=
  (Solvable.absent (fun b => (y b).act) (fun b => lift (y b) (i b) (j b))
    (transporterWord h l i j hi hj)).congr fun b =>
      congrArg bit (propext (lift_none (y b) (i b) (j b)))

theorem transport (g : ∀ b, (y b).N.G) (he : ∀ b, mover (y b) (i b) (j b) = some (g b)) :
    Scan.Table Γ (fun b => (y b).act (g b)) := by
  have r := (Solvable.parts (fun b => (y b).act) (fun b => lift (y b) (i b) (j b))
    h.data.degree (transporterWord h l i j hi hj)).2
  exact Word.congr r fun b => congrArg (Codec.permutation _).put
    (congrArg (y b).act (rep (y b) _ _ (he b)))



end GI.LogSquared.Wide.Wire.CoordinatePlay
end
