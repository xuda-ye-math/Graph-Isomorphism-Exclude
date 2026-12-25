module

public import Isomorphism.SingleExponential.Auxiliary.Forest.Select
public import GIReduce.Auxiliary.SingleExponential.Forest.Pointwise
public import GIMachine.First.Atom.Pointwise.Fast
public import GIMachine.First.Atom.Pointwise.Roster

@[expose] public section

/-!
# Pointwise stabilizers of the first two fibers

The faithful numbered view uses the original letter list. For each
fiber a filter gives exactly the prefix needed by strong generation.
The concatenated list determines both whether a split is needed and
membership in the resulting subgroup.
-/

noncomputable section
namespace GI.RAM.Auxiliary.SingleExponential.Adaptive.ForestRAM

open Formula First First.Image First.Quartic.Inflation Affine.Mixed GI.Position.Equalizer
open GI.Auxiliary.SingleExponential.Recursion GI.Auxiliary.SingleExponential
open TreeWire

def view (q : Instance) : Atom.View where
  G := q.G
  X := q.X
  D := Forest.Narrow.domain q
  n := q.degree
  e := (board q).rank
  order := by
    change q.D.letters.points.map (board q).rank = _
    rw [← Ordered.listing q.D.letters,List.map_map]
    simp [Function.comp_def,Ordered.slot,Cover.Board.rank,board]

theorem view_act (q : Instance) : (view q).act = action q := by
  change (board q).rank.permCongrHom.toMonoidHom.comp (RightAction.ofPerm q.π).toPerm = _
  rw [RightAction.toPerm_ofPerm]

namespace Input

variable {α : Type} {Γ : Context α} {q : α → Instance}
    {x : ∀ i, Frame Forest.history (q i)} (v : Input Γ x)
include v

theorem pointwise (r : ∀ i, Finset (q i).X)
    (h : Cover.Shown Γ (fun i => board (q i)) r) :
    PermList Γ (fun i => (Forest.Narrow.pointwise (x i) (r i)).map (action (q i))) := by
  have hg : PermList Γ (fun i => (x i).l.map (view (q i)).act) := by
    apply Word.congr v.generators
    intro i
    simp only [view_act]
    rfl
  have t := Atom.Pointwise.fastPointwise (fun i => view (q i)) (fun i => (x i).l)
    (fun i => (q i).D.letters.inside (r i)) (fun i => (view (q i)).D.points)
    v.degree hg (Cover.Shown.inside h) (Atom.Pointwise.all_points _ v.degree)
  apply Word.congr t
  intro i
  simp only [view_act]
  rfl

variable (R : ∀ i, Forest.Crown (x i)) (u : ∀ i, Forest.Top (x i))
    (hu : Cover.Shown Γ (fun i => board (q i)) (fun i => (u i).val))

include hu

theorem initialFiber (j : Fin 2) :
    Cover.Shown Γ (fun i => board (q i))
      (fun i => (R i).tile (u i) (Forest.Narrow.child (R i) (u i) j)) :=
  v.tile R u hu _ (Archive.Visible.get (children q _ _ v.forest hu)
    (fun i => Fin.castLE (Forest.Narrow.two (R i) (u i)) j) (Num.const _ j.val))

theorem stabilizers : PermList Γ (fun i =>
    (Forest.Narrow.generators (R i) (u i)).map (action (q i))) := by
  have a := v.pointwise _ (v.initialFiber R u hu 0)
  have b := v.pointwise _ (v.initialFiber R u hu 1)
  apply Word.congr (a.append b)
  intro i
  simp only [Forest.Narrow.generators,List.map_append]

variable (ht : ∀ i w, (R i).Thin w)

theorem full : Num Γ (fun i => bit (Forest.Narrow.Full (R i) (u i) (ht i))) := by
  apply (v.generators.included (v.stabilizers R u hu) v.degree).congr
  intro i
  rw [listGroup_map,listGroup_map,Subgroup.map_le_map_iff_of_injective (faithful _),
    Forest.Narrow.full_iff]

omit hu in
theorem narrowFailures : Failures Γ x (fun i w => Forest.Narrow.Full (R i) w (ht i)) := by
  let n := fun i => (leaders (x i)).length
  exact v.filter _ ((v.liftFin n).full (fun z => R z.1)
    (fun z => (leaders (x z.1)).get z.2) (Archive.Visible.entries (Family.typed v.tops))
    (fun z => ht z.1))

theorem narrow (hf : ∀ i, ¬Forest.Narrow.Full (R i) (u i) (ht i)) :
    Physical Γ x (fun i => Forest.Narrow.cut (R i) (u i) (ht i) (hf i)) := by
  refine ⟨v.forest,?_⟩
  intro β Δ e k he g hg
  have p := v.pull e k he
  have h := p.stabilizers (fun i => R (e i)) (fun i => u (e i)) (hu.pull e k he)
  apply (h.member hg p.degree).congr
  intro i
  rw [listGroup_map,Subgroup.mem_map_iff_mem (faithful _),Forest.Narrow.mem_cut]

end Input
end GI.RAM.Auxiliary.SingleExponential.Adaptive.ForestRAM
