module

public import Isomorphism.SingleExponential.Chief.Render.Separation
public import GIMachine.First.Align.OnList
public import GIMachine.First.Direct.Extension.Stabilizer

@[expose] public section

/-!
# Reading the chosen label transporter without changing the orbit traversal
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Terminal.SingleExponential

open Formula Image GI.Faithful GI.Vector.Affine GI.RAM.Quartic
open GI.Vector.Affine.Frame.Coordinate

open GI.Tables

namespace Point

variable {d : ℕ} (z : Point d) (i j : z.Label)

abbrev lift := Align.onList z.M.gens z.act i j

theorem lift_none : z.lift i j = Option.none ↔ z.mover i j = Option.none :=
  Option.map_eq_none_iff

theorem rep {g : z.M.G} (h : z.mover i j = some g) :
    Solvable.representative (z.lift i j) = g := by
  change Solvable.representative ((z.mover i j).map _) = _
  rw [h]
  rfl

end Point

variable {α : Type} {Γ : Context α} {d : α → ℕ} {z : ∀ i, Point (d i)}

variable (w : Shown Γ z) (l : Labels Γ z) (i j : ∀ b, (z b).Label)
    (hi : Num Γ (fun b => (i b).val)) (hj : Num Γ (fun b => (j b).val))

include w l hi hj

theorem transporterWord :
    Word Γ (fun b => Solvable.reply (z b).u ((z b).lift (i b) (j b))) := by
  let ps := fun b => (z b).M.gens.map ((z b).u.prod (z b).act.toPerm)
  have hp : Scan.Batch Γ ps := Direct.Extension.paired (fun b => (z b).M.gens)
    (fun b => (z b).u) (fun b => (z b).act.toPerm) w.data.degree l.count w.data.perms l.gens
  have header : Word Γ (fun b => Request.header (ps b)) :=
    w.data.degree.put.append (l.count.put.append hp)
  have req : Word Γ (fun b => Align.request (ps b) (i b) (j b)) :=
    header.append ((hi.add (Num.const _ 1)).put.append (hj.add (Num.const _ 1)).put)
  apply (Align.transport_word (ps := ps) (i := i) (j := j) req).congr
  intro b
  unfold Align.reply
  exact congrArg (Payload.cosetCodec _).option.put
    (Align.onList_project (z b).M.gens (z b).act (i b) (j b) (z b).u)

theorem noMover : Num Γ (fun b => bit ((z b).mover (i b) (j b) = none)) :=
  (Solvable.absent (fun b => (z b).u) (fun b => (z b).lift (i b) (j b))
    (transporterWord w l i j hi hj)).congr fun b =>
      congrArg bit (propext ((z b).lift_none (i b) (j b)))

theorem mover (g : ∀ b, (z b).M.G) (h : ∀ b, (z b).mover (i b) (j b) = some (g b)) :
    Scan.Table Γ (fun b => (z b).u (g b)) := by
  have r := (Solvable.parts (fun b => (z b).u) (fun b => (z b).lift (i b) (j b))
    w.data.degree (transporterWord w l i j hi hj)).2
  exact Word.congr r fun b => congrArg (Codec.permutation _).put
    (congrArg (z b).u ((z b).rep _ _ (h b)))

end GI.RAM.First.Quartic.Inflation.Affine.Terminal.SingleExponential
