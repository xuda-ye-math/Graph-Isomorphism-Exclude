module

public import Isomorphism.LogSquared.LocalRAM.Singleton

@[expose] public section

/-! # Computing the exact regular tag used by the mask -/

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

open GI.RAM.First.Quartic.Inflation.Affine.Height
open GI.Quartic.OrdinaryRAM.Regular.Rows.RowMarks (Catalogue)

namespace Tag

variable {α : Type} {Γ : Context α} {v : α → Atom.View}
    {l : ∀ i, List (v i).G} {g : ∀ i, (v i).G}
open GI.Height.Compute GI.Tables.Fixed.Recognition

variable {x : α → Catalogue} (h : Catalogue.Display Γ x) (hs : ∀ i, (x i).degree = 0)
open GI.Quartic.OrdinaryRAM.Regular.Rows.RowMarks
open GI.Tables.Fixed

theorem small (y : Catalogue) (hr : GI.Height.letters y.v.G < 9) : y.degree = 0 := by
  let _ := y.simple
  let _ := y.finite
  let _ := y.perfect
  exact y.small_iff.mpr ((Detect.recognize_none y.v.D y.s y.hs).mpr hr)

theorem table_eq {d : ℕ} {j : Internal d} (F : Frame j) (a : F.Axis)
    (hr : GI.Height.letters (F.Atom a) < 9) :
    Marks.table F a = (catalogue F a).roster := by
  let c := catalogue F a
  have eq : (F.alphabet a).points.length = c.order :=
    ((F.alphabet a).small_card hr).trans (order_eq c.v.D c.s c.hs).symm
  rw [Marks.table,eq]
  rfl

theorem tagIndex : TagIndex := by
  intro β Δ d j F a hd hr
  let c := fun i => catalogue (F i) (a i)
  let l := fun i => Marks.table (F i) (a i)
  have hs : ∀ i, (c i).degree = 0 := fun i => small (c i) (hr i)
  have hl : Shown Δ (fun i => (c i).v) l := by
    have eq : l = (fun i => (c i).roster) := funext fun i => table_eq (F i) (a i) (hr i)
    rw [eq]
    exact (hd.regular hs).roster
  let _ : ∀ i, IsSimpleGroup (c i).v.G := fun i => (c i).simple
  let _ : ∀ i, Group.IsPerfect (c i).v.G := fun i => (c i).perfect
  have ht := selected (v := fun i => (c i).v) (l := l) hd.length hl
    (fun i => Joint.Sparse.marker (Marks.number (F i) (a i) (hr i)))
    (fun _ => Joint.Sparse.nontrivial _) (fun i => Marks.full (F i) (a i) (hr i))
  exact locate (x := c) hd hs (fun i => Marks.tag (F i) (a i) (hr i)) ht
    (fun i => (((F i).alphabet (a i)).small (hr i) _).mpr ⟨_,rfl⟩)

end Tag

end Bilateral
end GI.LogSquared.Wide.Wire
end
