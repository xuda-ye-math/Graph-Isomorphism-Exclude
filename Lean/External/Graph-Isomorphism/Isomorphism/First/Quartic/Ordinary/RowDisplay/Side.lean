module

public import Isomorphism.First.Quartic.Ordinary.RowDisplay.Basic

@[expose] public section

/-!
# Restriction to one aligned side

The side keeps its roots in the order supplied by the projection of
the input coset. Top and point actions are transported using the
faithful domain. The owner map and the top action on rows do not change.
-/

noncomputable section

namespace GI.Quartic.OrdinaryRAM.Regular.Rows.Panel

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.Faithful GI.Faithful.Linked GI.RAM.ShortRead

variable {α : Type} {Γ : Formula.Context α} {p : α → Panel}

theorem side_list (p : Panel) (A : p.x.Side) {n : ℕ} (f : p.G →* Perm n) :
    (p.side A).x.generators.map (f.comp A.group.subtype) = A.generators.map f := by
  change (Service.liftList A.group A.generators A.generated.le).map
    (f ∘ A.group.subtype) = _
  rw [← List.map_map,Service.liftList_map]

namespace Known

variable (h : Known Γ p)
include h

theorem on_top (l : ∀ i, List (p i).G)
    (hl : PermList Γ (fun i => (l i).map (p i).u)) :
    PermList Γ (fun i => (l i).map (p i).q) :=
  Atom.Lift.transfer (fun i => (p i).u) (fun i => (p i).q)
    (fun i => (p i).x.faithful) (fun i => (p i).x.generators) l
    (fun i => (p i).x.generated) h.degree h.topDegree h.cover h.top hl

theorem on_marks (l : ∀ i, List (p i).G)
    (hl : PermList Γ (fun i => (l i).map (p i).u)) :
    PermList Γ (fun i => (l i).map (p i).points) :=
  Atom.Lift.transfer (fun i => (p i).u) (fun i => (p i).points)
    (fun i => (p i).x.faithful) (fun i => (p i).x.generators) l
    (fun i => (p i).x.generated) h.degree h.marks h.cover h.action hl

theorem joint (l : ∀ i, List (p i).G)
    (hl : PermList Γ (fun i => (l i).map (p i).u)) :
    PermList Γ (fun i => (l i).map (p i).joint) :=
  Atom.Pointwise.join_list l (fun i => (p i).q) (fun i => (p i).joint)
    (fun i => (p i).points) h.topDegree h.marks (h.on_top l hl) (h.on_marks l hl)
    (fun i g => Lift.left ((p i).q g,(p i).points g))
    (fun i g => Lift.right ((p i).q g,(p i).points g))

theorem side (A : ∀ i, (p i).x.Side)
    (hl : PermList Γ (fun i => (A i).generators.map (p i).u)) :
    Known Γ (fun i => (p i).side (A i)) := by
  refine ⟨h.parameter,h.degree,h.topDegree,h.rows,h.marks,?_,?_,h.numbered,?_,?_,?_⟩
  · exact Word.congr hl fun i => congrArg (Codec.permutation _).list.put
      (side_list (p i) (A i) (p i).u).symm
  · exact Word.congr (h.on_top _ hl) fun i => congrArg (Codec.permutation _).list.put
      (side_list (p i) (A i) (p i).q).symm
  · exact Word.congr (h.on_marks _ hl) fun i => congrArg (Codec.permutation _).list.put
      (side_list (p i) (A i) (p i).points).symm
  · intro β Δ e inc
    exact h.ownerAt inc
  intro β Δ e inc
  exact h.rowAt inc

theorem lift_list (l : ∀ i, List (p i).G)
    (hl : PermList Γ (fun i => (l i).map (p i).u)) :
    PermList Γ (fun i => ((l i).map (p i).x.P.lift).map (p i).x.permutation) := by
  apply Word.congr (h.joint l hl)
  intro i
  dsimp only
  rw [List.map_map]
  rfl

theorem lifts : PermList Γ (fun i => (p i).x.lifts.map (p i).x.permutation) :=
  h.lift_list _ h.cover

theorem old :
    Word Γ (fun i => Pullback.coset (p i).x.permutation (p i).x.old) :=
  Paired.all (fun i => (p i).x.permutation) (fun i => (p i).x.lifts)
    (h.topDegree.add h.marks) h.lifts

end Known
end GI.Quartic.OrdinaryRAM.Regular.Rows.Panel

