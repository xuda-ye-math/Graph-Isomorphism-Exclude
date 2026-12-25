module

public import Isomorphism.First.Quartic.Ordinary.RowSource.Top
public import Isomorphism.First.Quartic.Ordinary.Residual.Visible
public import Isomorphism.First.Quartic.Ordinary.LayerPair.Fiber
public import GIMachine.First.Atom.Lift.Result

@[expose] public section

/-!
# Reading the top action on child generators

The first representation of the ambient group is faithful. The
ordered images on its generators therefore suffice to evaluate the
top action on any requested list. On a paired request the first
block of the numbered permutation is its original left coordinate.
-/

namespace GI.Quartic.OrdinaryRAM.Regular.Layers.ChildTop

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.Faithful GI.Faithful.Ordinary
open GI.RAM.Quartic.Aligned.Common

variable {α : Type} {Γ : Formula.Context α} {d : α → ℕ} {j : ∀ i, Internal (d i)}
    {F : ∀ i, Frame (j i)}

theorem read (h : Word Γ (fun i => visiblePacket (F i))) :
    TopData Γ F ∧ Word Γ (fun i => packet (F i)) := by
  obtain ⟨t,p⟩ := Fields.split (w := fun i => top (F i)) (tail := fun i => packet (F i)) h
  exact ⟨TopData.read t,p⟩

theorem write (ht : TopData Γ F) (h : Word Γ (fun i => packet (F i))) :
    Word Γ (fun i => visiblePacket (F i)) :=
  (Fields.frame_word ht.write).append h

variable {x : α → Input} (hx : Given Γ x) (ht : TopData Γ (fun i => (x i).F))

include hx ht in
theorem transfer (l : ∀ i, List (x i).j.cover.group)
    (hl : PermList Γ (fun i => (l i).map (x i).j.cover.group.subtype)) :
    PermList Γ (fun i => (l i).map (x i).F.top) :=
  Atom.Lift.transfer (fun i => (x i).j.cover.group.subtype) (fun i => (x i).F.top)
    (fun i => (x i).j.cover.group.subtype_injective) (fun i => (x i).j.cover.generators)
    l (fun i => (x i).j.cover.generated) hx.size ht.degree hx.generators ht.generators hl

theorem first_block (a : Input) (g : a.F.PairedGroup) (u : Fin a.j.degree) :
    g.val (Fin.castAdd a.j.degree u) = Fin.castAdd a.j.degree ((a.F.readLeft g).val u) := by
  rw [← a.F.readPair_action g]
  exact Lift.left ((a.F.readLeft g).val,(a.F.readRight g).val) u

include hx ht in
theorem pairedList (l : ∀ i, List (x i).F.PairedGroup)
    (hl : PermList Γ (fun i => (l i).map (x i).F.PairedGroup.subtype)) :
    PermList Γ (fun i => (l i).map (x i).F.pairedTop) := by
  have left := Atom.Pointwise.left_list l (fun i g => ((x i).F.readLeft g).val)
    (fun _ g => g.val) hx.size hx.size hl (fun i => first_block (x i))
  have h := transfer hx ht (fun i => (l i).map (x i).F.readLeft) (by
    simp_rw [List.map_map]
    exact left)
  simp_rw [List.map_map] at h
  exact h

end GI.Quartic.OrdinaryRAM.Regular.Layers.ChildTop
