module

public import Isomorphism.First.Quartic.Ordinary.ChildTop.Transport
public import Isomorphism.First.Quartic.Ordinary.LayerFrame.Direct
public import Isomorphism.First.Quartic.Ordinary.LayerFrame.Numbered

@[expose] public section

/-!
# Passing the top action to ordinary child frames

Upper and paired frame creation both recompress the cover. The
resulting generator order is used to request the new action tables.
The paired construction is independent of the chosen denominator
and of the coset defining its right-hand side.
-/

namespace GI.Quartic.OrdinaryRAM.Regular.Layers.ChildTop

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.Faithful GI.Faithful.Ordinary GI.Faithful.Layer

variable {α : Type} {Γ : Formula.Context α} {x : α → Input}

theorem parse (hd : Num Γ (fun i => (x i).d))
    (h : Word Γ (fun i => Codec.nat.put (x i).m ++ visiblePacket (x i).F)) :
    Given Γ x ∧ TopData Γ (fun i => (x i).F) := by
  obtain ⟨hm,hf⟩ := Labels.readNat h
  obtain ⟨ht,hp⟩ := read (F := fun i => (x i).F) hf
  exact ⟨⟨hd,hm,hp⟩,ht⟩

variable (hx : Given Γ x) (ht : TopData Γ (fun i => (x i).F))

include hx ht

theorem input : Word Γ (fun i => Codec.nat.put (x i).m ++ visiblePacket (x i).F) :=
  hx.measure.put.append (write ht hx.frame)

theorem upper (B : ∀ i, Slice (x i).j.base) (h : ∀ i, (x i).F.Bundled (B i)) :
    TopData Γ (fun i => (x i).F.upperFrame (B i) (h i)) :=
  ⟨ht.degree,transfer hx ht (fun i => (x i).j.base.domain.reduce (x i).j.cover.generators)
    (Visible.reduce (j := fun i => (x i).j) hx.size (fun i => (x i).j.cover.generators)
      hx.generators)⟩

theorem direct : TopData Γ (fun i => (x i).F.direct) :=
  upper hx ht (fun i => (x i).F.witnessSlice) (fun i => (x i).F.bundled_witness)

theorem pairedImages (hm : ∀ i, 0 < (x i).F.m) :
    PermList Γ (fun i =>
      (x i).F.numberedFiber.cover.generators.map (x i).F.pairedTop) :=
  pairedList hx ht (fun i => (x i).F.numberedFiber.cover.generators)
    (Visible.numbered (fun i => (x i).F.numberedFiber) (hx.size.add hx.size)
      (fun i => (x i).F.fiberGenerators) (Pair.fiberGenerators hx hm))

theorem pairedFrame (hm : ∀ i, 0 < (x i).F.m)
    (B : ∀ i, Slice (x i).j.base) (h : ∀ i, (x i).F.Bundled (B i))
    (z : ∀ i, GeneratorCoset (x i).F.Fiber) :
    TopData Γ (fun i => (x i).F.pairedFrame (B i) (h i) (z i)) :=
  ⟨ht.degree,pairedImages hx ht hm⟩

theorem paired (hm : ∀ i, 0 < (x i).F.m) (z : ∀ i, GeneratorCoset (x i).F.Fiber) :
    TopData Γ (fun i => (x i).F.paired (z i)) :=
  pairedFrame hx ht hm (fun i => (x i).F.witnessSlice)
    (fun i => (x i).F.bundled_witness) z

theorem original (hm : ∀ i, 0 < (x i).F.m) (z : ∀ i, GeneratorCoset (x i).F.Fiber) :
    TopData Γ (fun i => (x i).F.originalFrame (z i)) :=
  pairedFrame hx ht hm (fun i => Slice.start (x i).j.base)
    (fun i => (x i).F.bundled_start) z

end GI.Quartic.OrdinaryRAM.Regular.Layers.ChildTop
