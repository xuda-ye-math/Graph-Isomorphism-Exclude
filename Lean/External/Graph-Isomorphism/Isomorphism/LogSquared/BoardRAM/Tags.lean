module

public import Isomorphism.LogSquared.BoardRAM.Orbits
public import Isomorphism.LogSquared.LocalRAM.RegularTag

@[expose] public section

/-! # The first nontrivial marker in a regular alphabet -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.ShortBoards
open GI.RAM GI.RAM.First GI.RAM.Formula GI.RAM.First.Image GI.Faithful
open GI.Quartic.OrdinaryRAM.Regular.Rows
open GI.Quartic.OrdinaryRAM.Regular.Rows.RowMarks
open GI.RAM.First.Quartic.LabelScheme (bit_eq_num)

variable {α β : Type} {Γ : Formula.Context α} {Δ : Formula.Context β}
set_option maxRecDepth 2600
set_option maxHeartbeats 650000

open GI.Quartic.Large.Linear.Jobs.ChartRAM
open GI.Abelian.Preliminary
open GI.LogSquared.Boards
open GI.Quartic.OrdinaryRAM.Regular
open GI.Tables GI.Tables.Fixed GI.LogSquared.Feedback
open GI.RAM.ShortRead
open GI.RAM.First.Quartic.Inflation.Affine.Height
open GI.Height.Compute GI.Tables.Fixed.Recognition
open GI.RAM.Quartic.Aligned.Common

abbrev key (x : Layer) (hm : x.X.MaskSpec) (a : Slots x) :=
  Heavy.catalogue (x.X.onKernel hm) (x.board a.1) (x.simple_embeds a.1) a.2

theorem roster (x : Layer) (hm : x.X.MaskSpec) (a : Slots x)
    (hs : GI.Height.letters (Boards.Atom a) < 9) :
    Boards.table a = (key x hm a).roster := by
  let c := key x hm a
  have eq : (Boards.alpha a).points.length = c.order :=
    ((Boards.alpha a).small_card hs).trans (order_eq c.v.D c.s c.hs).symm
  rw [Boards.table,eq]
  rfl

variable {x : α → Layer} (hm : ∀ i, (x i).X.MaskSpec) (a : ∀ i, Slots (x i))
   (hd : Catalogue.Display Γ (fun i => key (x i) (hm i) (a i)))

include hd
theorem regular : Num Γ (fun i => bit (GI.Height.letters (Boards.Atom (a i)) < 9)) := by
  apply (bit_isZero hd.degree).congr
  intro i
  let c := key (x i) (hm i) (a i)
  let _ := c.simple
  let _ := c.finite
  let _ := c.perfect
  exact congrArg bit (propext (c.small_iff.trans (Detect.recognize_none c.v.D c.s c.hs)))

theorem tag_number (hr : ∀ i, GI.Height.letters (Boards.Atom (a i)) < 9) :
    Num Γ (fun i => (Boards.seed (a i) (hr i)).2.2.val) := by
  let c := fun i => key (x i) (hm i) (a i)
  let l := fun i => Boards.table (a i)
  have hs : ∀ i, (c i).degree = 0 := fun i => Bilateral.Tag.small (c i) (hr i)
  have hl : Shown Γ (fun i => (c i).v) l := by
    have eq : l = (fun i => (c i).roster) := funext fun i => roster (x i) (hm i) (a i) (hr i)
    rw [eq]
    exact (hd.regular hs).roster
  let _ : ∀ i, IsSimpleGroup (c i).v.G := fun i => (c i).simple
  let _ : ∀ i, Group.IsPerfect (c i).v.G := fun i => (c i).perfect
  have ht := Bilateral.Tag.selected (v := fun i => (c i).v) (l := l) hd.length hl
    (fun i => Joint.Sparse.marker (Boards.number (a i) (hr i)))
    (fun _ => Joint.Sparse.nontrivial _) (fun i => Boards.full (a i) (hr i))
  exact Bilateral.Tag.locate (x := c) hd hs (fun i => Boards.tag (a i) (hr i)) ht
    (fun i => ((Boards.alpha (a i)).small (hr i) _).mpr ⟨_,rfl⟩)

end GI.LogSquared.Wide.Wire.ShortBoards
end
