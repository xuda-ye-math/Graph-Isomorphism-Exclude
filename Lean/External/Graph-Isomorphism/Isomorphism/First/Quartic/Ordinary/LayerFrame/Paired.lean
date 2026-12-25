module

public import Isomorphism.First.Quartic.Ordinary.LayerFrame.Numbered
public import Isomorphism.First.Quartic.Ordinary.LayerFrame.Direct
public import Isomorphism.First.Quartic.Ordinary.LayerFrame.Slots
public import Isomorphism.First.Quartic.Ordinary.LayerPair.Fiber

@[expose] public section

/-!
# Upper packets on the numbered fiber product

Both cosets acquire the doubled denominator before the generator
lists are compressed. The slot key uses only the occupied coordinates
of the original action. The same construction works for the original
denominator and for the new witness slice.
-/

namespace GI.Quartic.OrdinaryRAM.Regular.Layers.Visible

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.Faithful.Ordinary GI.Faithful.Layer GI.RAM.ShortRead

variable {α : Type} {Γ : Formula.Context α}

theorem original_pos {d : ℕ} {j : Internal d} {F : Frame j}
    (hn : 0 < j.degree) (z : GeneratorCoset F.Fiber) :
    0 < (F.originalFrame z).m := by
  have h : 0 < F.occupied.card := Finset.card_pos.mpr
    ⟨_,(F.position ⟨0,hn⟩).property⟩
  change 0 < F.occupied.card + F.occupied.card
  omega

variable {x : α → Input} (hx : Given Γ x) (hm : ∀ i, 0 < (x i).F.m)
    (hp : ∀ i, FrameTable.Pointwise (x i).F)

include hx hm hp

set_option maxHeartbeats 520000 in
theorem twoCopies (B : ∀ i, Slice (x i).j.base) (h : ∀ i, (x i).F.Bundled (B i))
    (hb : Word Γ (fun i => (B i).generatorBits))
    (z : ∀ i, GeneratorCoset (x i).F.Fiber) (hz : Word Γ (fun i => (x i).packed (z i))) :
    Word Γ (fun i => packet ((x i).F.pairedFrame (B i) (h i) (z i))) := by
  let F := fun i => (x i).F
  let R := fun i => (F i).numberedFiber
  let l := fun i => (F i).pairedRels (B i) (h i).inside
  have hn := hx.size.add hx.size
  have hk := pairedKey (F := F) hx.size hx.parts.1
  have hs := Pair.pairedRels hx B hb (fun i => (h i).inside)
  have kernel := Pair.doubled hx (fun i => (F i).kernel) (fun _ => le_rfl)
    (fun i => (F i).generators) (fun i => (F i).generated) (hx.kernel hm)
  have kr := numbered R hn (fun i => (F i).doubledList (F i).kernel le_rfl
    (F i).generators (F i).generated) kernel
  have amb := numbered R hn (fun i => (F i).fiberGenerators) (Pair.fiberGenerators hx hm)
  have rel := numbered R hn l hs
  have left := enlarged R hn l hs z (Pair.packed hx z hz)
  have right := enlarged R hn l hs (fun i => (F i).diagonalCoset) (Pair.diagonal hx)
  exact writePacket (d := fun i => (x i).d)
    (j := fun i => (F i).pairedRequest (B i) (h i).full (h i).inside (z i))
    (F := fun i => (F i).pairedFrame (B i) (h i) (z i)) hn hk
    (fun i => paired_pointwise (hp i) (B i) (h i) (z i)) kr amb rel left right

theorem original (z : ∀ i, GeneratorCoset (x i).F.Fiber)
    (hz : Word Γ (fun i => (x i).packed (z i))) :
    Word Γ (fun i => packet ((x i).F.originalFrame (z i))) :=
  twoCopies hx hm hp (fun i => Slice.start (x i).j.base)
    (fun i => (x i).F.bundled_start)
    (reduce (j := fun i => (x i).j) hx.size (fun i => (x i).j.cover.relations) hx.relations) z hz

theorem doubled (z : ∀ i, GeneratorCoset (x i).F.Fiber)
    (hz : Word Γ (fun i => (x i).packed (z i))) :
    Given Γ (fun i => (x i).double (z i)) :=
  ⟨hx.degree,hx.measure,original hx hm hp z hz⟩

theorem paired (hw : Word Γ (fun i => (x i).F.witnessSlice.generatorBits))
    (z : ∀ i, GeneratorCoset (x i).F.Fiber) (hz : Word Γ (fun i => (x i).packed (z i))) :
    Word Γ (fun i => packet ((x i).F.paired (z i))) :=
  twoCopies hx hm hp (fun i => (x i).F.witnessSlice)
    (fun i => (x i).F.bundled_witness) hw z hz

end GI.Quartic.OrdinaryRAM.Regular.Layers.Visible
