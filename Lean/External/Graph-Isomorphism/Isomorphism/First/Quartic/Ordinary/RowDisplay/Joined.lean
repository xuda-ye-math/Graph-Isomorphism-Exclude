module

public import Isomorphism.First.Quartic.Ordinary.RowDisplay.Side
public import GIMachine.First.Atom.Pointwise.Domain

@[expose] public section

/-!
# A faithful table for sifting selected marks

The first block is faithful on the cover. The second block records
the action on marks. The stabilizer base deliberately fixes selected
marks before processing the original domain.
-/

noncomputable section

namespace GI.Quartic.OrdinaryRAM.Regular.Rows.Panel

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.Faithful GI.Faithful.Linked
open GI.RAM.First.Atom.Pointwise

variable (p : Panel)

abbrev view : Atom.View where
  G := p.G
  X := Fin p.m
  eqG := Classical.typeDecidableEq _
  D :=
    { ρ := RightAction.ofPerm p.u
      faithful := by rw [RightAction.toPerm_ofPerm]; exact p.x.faithful
      points := List.finRange _
      covers := List.mem_finRange
      nodup := List.nodup_finRange _ }
  n := p.m
  e := Equiv.refl _
  order := List.map_id _

theorem view_act : p.view.act = p.u := by
  apply MonoidHom.ext
  intro g
  change (Equiv.refl _).permCongrHom ((RightAction.ofPerm p.u).toPerm g) = _
  rw [RightAction.toPerm_ofPerm]
  rfl

abbrev both := joined p.view p.x.input.S.points (Equiv.refl _)

theorem act_left (g : p.G) (i : Fin p.m) :
    p.both.act g (Fin.castAdd p.n i) = Fin.castAdd p.n (p.u g i) := by
  rw [← p.view_act]
  exact left_action p.view p.x.input.S.points (Equiv.refl _) g i

theorem act_right (g : p.G) (y : Fin p.n) :
    p.both.act g (Fin.natAdd p.m y) = Fin.natAdd p.m (p.points g y) := by
  have e := right_action p.view p.x.input.S.points (Equiv.refl _) g y
  change _ = Fin.natAdd p.m (((RightAction.ofPerm p.points).toPerm g) y) at e
  rw [RightAction.toPerm_ofPerm] at e
  exact e

abbrev numbered (l : List (Fin p.n)) :=
  (l.map (Sum.inr (α := Fin p.m))).map fun y => (p.both.e y).val

theorem numbered_eq (l : List (Fin p.n)) :
    p.numbered l = l.map (fun y => p.m + y.val) := by
  unfold numbered
  rw [List.map_map]
  apply List.map_congr_left
  intro y _
  exact congrArg Fin.val (number_right p.view p.x.input.S.points (Equiv.refl _) y)

namespace Known

variable {α : Type} {Γ : Formula.Context α} {p : α → Panel} (h : Known Γ p)
include h

theorem joined (l : ∀ i, List (p i).G)
    (hl : PermList Γ (fun i => (l i).map (p i).u)) :
    PermList Γ (fun i => (l i).map (p i).both.act) :=
  join_list l (fun i => (p i).u) (fun i => (p i).both.act) (fun i => (p i).points)
    h.degree h.marks hl (h.on_marks l hl) (fun i => (p i).act_left)
    (fun i => (p i).act_right)

theorem kernel (l : ∀ i, List (p i).G)
    (hl : PermList Γ (fun i => (l i).map (p i).u)) :
    PermList Γ (fun i => ((p i).x.input.lift (l i)).kernel.map (p i).u) :=
  First.Quartic.Inflation.Affine.TopOnly.Columns.kernel
    (fun i => (p i).u) (fun i => (p i).v) (fun i => (p i).x.P.top)
    l h.degree h.topDegree hl (h.on_top l hl)

theorem fix (l : ∀ i, List (p i).G)
    (hl : PermList Γ (fun i => (l i).map (p i).u))
    (ys : ∀ i, List (Fin (p i).n))
    (hy : Word Γ (fun i => Codec.nat.list.put ((p i).numbered (ys i)))) :
    PermList Γ (fun i => ((p i).x.input.fix (ys i) (l i)).map (p i).u) := by
  let t := fun i => ((p i).x.input.lift (l i)).kernel
  have hz := h.joined t (h.kernel l hl)
  have hs := fastPointwise (fun i => (p i).both) t
    (fun i => (ys i).map Sum.inr) (fun i => Input.tailPoints (p i).m (p i).n)
    (h.degree.add h.marks) hz hy (original_points (fun i => (p i).view)
      (fun i => (p i).x.input.S.points) (fun _ => Equiv.refl _) h.degree)
  exact left_list (m := fun i => (p i).n)
    (fun i => (p i).x.input.fix (ys i) (l i)) (fun i => (p i).u)
    (fun i => (p i).both.act) h.degree h.marks hs (fun i => (p i).act_left)

end Known
end GI.Quartic.OrdinaryRAM.Regular.Rows.Panel

