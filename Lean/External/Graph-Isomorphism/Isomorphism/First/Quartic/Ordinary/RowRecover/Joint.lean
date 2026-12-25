module

public import Isomorphism.First.Quartic.Ordinary.RowRecover.Incidence
public import GIMachine.First.Atom.Recover
public import GIMachine.First.Atom.Pointwise.Domain
public import GIMachine.Quartic.Affine.TopOnly.Columns

@[expose] public section

/-!
# Sifting on the joint cover and point action

The base starts with the selected points and ends with the entire
faithful domain, in that order. The two components have different
degrees. The point component can have an arbitrary kernel.
-/

noncomputable section

namespace GI.RAM.Quartic.Focus

open Formula First First.Image First.Atom.Pointwise GI.Faithful GI.Faithful.Linked

section

variable {d m s k n : ℕ} {G Q : Type} [Group G] [Group Q]

abbrev view (R : Numbered d m G) : Atom.View where
  G := G
  X := Fin m
  eqG := Classical.typeDecidableEq _
  D :=
    { ρ := RightAction.ofPerm R.action
      faithful := by rw [RightAction.toPerm_ofPerm]; exact R.injective
      points := List.finRange _
      covers := List.mem_finRange
      nodup := List.nodup_finRange _ }
  n := m
  e := Equiv.refl _
  order := List.map_id _

theorem view_act (R : Numbered d m G) : (view R).act = R.action := by
  apply MonoidHom.ext
  intro g
  change (Equiv.refl _).permCongrHom ((RightAction.ofPerm R.action).toPerm g) = _
  rw [RightAction.toPerm_ofPerm]
  rfl

variable (t : Input d m s k n G Q)

abbrev both := joined (view t.coverNumbered) t.S.points (Equiv.refl _)

theorem act_left (g : G) (i : Fin m) :
    (both t).act g (Fin.castAdd n i) = Fin.castAdd n (t.cover g i) := by
  have e := left_action (view t.coverNumbered) t.S.points (Equiv.refl _) g i
  rw [view_act] at e
  exact e

theorem act_right (g : G) (y : Fin n) :
    (both t).act g (Fin.natAdd m y) = Fin.natAdd m (t.S.points.toPerm g y) :=
  right_action (view t.coverNumbered) t.S.points (Equiv.refl _) g y

abbrev indices (l : List (Fin n)) :=
  (l.map (Sum.inr (α := Fin m))).map fun y => ((both t).e y).val

theorem indices_eq (l : List (Fin n)) :
    indices t l = l.map (fun y => m + y.val) := by
  unfold indices
  rw [List.map_map]
  apply List.map_congr_left
  intro y _
  exact congrArg Fin.val (number_right (view t.coverNumbered) t.S.points (Equiv.refl _) y)

end

namespace Data

variable {α : Type} {Γ : Context α} {d m s k n : α → ℕ}
    {G Q : α → Type} [∀ a, Group (G a)] [∀ a, Group (Q a)]
    {t : ∀ a, Input (d a) (m a) (s a) (k a) (n a) (G a) (Q a)}
    (h : Data Γ t)
include h

theorem jointList (l : ∀ a, List (G a))
    (hl : PermList Γ (fun a => (l a).map (t a).cover)) :
    PermList Γ (fun a => (l a).map (both (t a)).act) :=
  join_list l (fun a => (t a).cover) (fun a => (both (t a)).act)
    (fun a => (t a).S.points.toPerm) h.degree h.pointCount hl (h.pointAction.transfer l hl)
    (fun a => act_left (t a)) (fun a => act_right (t a))

theorem jointElement (g : ∀ a, G a)
    (hg : Scan.Table Γ (fun a => (t a).cover (g a))) :
    Scan.Table Γ (fun a => (both (t a)).act (g a)) :=
  join_table h.degree h.pointCount hg (h.pointAction.element g hg)
    (fun a => act_left (t a) (g a)) (fun a => act_right (t a) (g a))

theorem liftKernel (l : ∀ a, List (G a))
    (hl : PermList Γ (fun a => (l a).map (t a).cover)) :
    PermList Γ (fun a => ((t a).lift (l a)).kernel.map (t a).cover) :=
  First.Quartic.Inflation.Affine.TopOnly.Columns.kernel
    (fun a => (t a).cover) (fun a => (t a).numbered.action) (fun a => (t a).S.top)
    l h.degree h.topDegree hl (h.quotient.transfer l hl)

theorem fix (l : ∀ a, List (G a))
    (hl : PermList Γ (fun a => (l a).map (t a).cover))
    (ys : ∀ a, List (Fin (n a)))
    (hy : Word Γ (fun a => Codec.nat.list.put (indices (t a) (ys a)))) :
    PermList Γ (fun a => ((t a).fix (ys a) (l a)).map (t a).cover) := by
  let w := fun a => ((t a).lift (l a)).kernel
  have hz := h.jointList w (h.liftKernel l hl)
  have hs := fastPointwise (fun a => both (t a)) w
    (fun a => (ys a).map Sum.inr) (fun a => Input.tailPoints (m a) (n a))
    (h.degree.add h.pointCount) hz hy (original_points (fun a => view (t a).coverNumbered)
      (fun a => (t a).S.points) (fun _ => Equiv.refl _) h.degree)
  exact left_list (m := n) (fun a => (t a).fix (ys a) (l a))
    (fun a => (t a).cover) (fun a => (both (t a)).act) h.degree h.pointCount hs
    (fun a => act_left (t a))

end Data
end GI.RAM.Quartic.Focus

