module

public import Isomorphism.First.Quartic.Ordinary.LayerFrame.Pointwise
public import Isomorphism.First.Quartic.Ordinary.LayerFrame.Local
public import Isomorphism.First.Quartic.Ordinary.LayerPair.Packet
public import Isomorphism.First.Alternative.Short.Pullback.Coset

@[expose] public section

/-!
# The direct upper frame in the ordinary dialogue

Append the new relations to both cosets, keeping their respective
representatives. Compress the ambient generators and the old kernel
generators separately. The coordinate key stays unchanged while the
installed vector is rebuilt for the two new lists.
-/

namespace GI.Quartic.OrdinaryRAM.Regular.Layers.Visible

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.Faithful.Ordinary GI.Faithful.Layer GI.RAM.ShortRead

variable {α : Type} {Γ : Formula.Context α} {d : α → ℕ} {j : ∀ i, Internal (d i)}
    {F : ∀ i, Frame (j i)}

theorem writePacket (hn : Num Γ (fun i => (j i).degree))
    (hk : Word Γ (fun i => FrameTable.Promotion.key (F i).owner))
    (hp : ∀ i, FrameTable.Pointwise (F i))
    (hr : PermList Γ (fun i => (F i).generators.map (j i).cover.group.subtype))
    (hg : PermList Γ (fun i => (j i).cover.generators.map (j i).cover.group.subtype))
    (hs : PermList Γ (fun i => (j i).cover.relations.map (j i).cover.group.subtype))
    (hl : Word Γ (fun i => Pullback.coset (j i).cover.group.subtype (j i).left))
    (hu : Word Γ (fun i => Pullback.coset (j i).cover.group.subtype (j i).right)) :
    Word Γ (fun i => packet (F i)) := by
  have v := installed (F := F) hn hk hp hr hs
  have hw : Word Γ (fun i => (j i).payload.encode) :=
    hn.put.append (Word.append hg (Word.append hs (hl.append hu)))
  exact (GI.RAM.Quartic.Aligned.Common.Fields.frame_word hk).append
    ((GI.RAM.Quartic.Aligned.Common.Fields.frame_word v).append hw)

theorem reduce (hn : Num Γ (fun i => (j i).degree))
    (l : ∀ i, List (j i).cover.group)
    (hl : PermList Γ (fun i => (l i).map (j i).cover.group.subtype)) :
    PermList Γ (fun i => ((j i).base.domain.reduce (l i)).map (j i).cover.group.subtype) := by
  apply Word.congr (hl.compressed hn)
  intro i
  exact congrArg (Codec.permutation _).list.put
    (Atom.Grow.reduce_map (j i).base.domain (j i).cover.group.subtype
      (j i).cover.group.subtype_injective (l i)).symm

theorem extended (hn : Num Γ (fun i => (j i).degree))
    (B : ∀ i, Slice (j i).base) (hb : Word Γ (fun i => (B i).generatorBits))
    (p : ∀ i, GeneratorCoset (j i).cover.group)
    (hw : Word Γ (fun i => Pullback.coset (j i).cover.group.subtype (p i))) :
    Word Γ (fun i => Pullback.coset (j i).cover.group.subtype ((B i).extended (p i))) := by
  obtain ⟨hg,hr⟩ := Pullback.parts (fun i => (j i).cover.group.subtype) p hn hw
  have hs : PermList Γ (fun i => (B i).gens.map (j i).cover.group.subtype) := hb
  let l : ∀ i, List (j i).cover.group := fun i => (B i).gens
  have h := reduce (j := j) hn (fun i => (p i).generators ++ l i) (by
    apply Word.congr (hg.append hs)
    intro i
    exact congrArg (Codec.permutation (j i).degree).list.put
      (List.map_append (f := (j i).cover.group.subtype) (l₁ := (p i).generators) (l₂ := l i)).symm)
  exact Word.append h hr

variable {x : α → Input} (hx : Given Γ x) (hm : ∀ i, 0 < (x i).F.m)
    (hp : ∀ i, FrameTable.Pointwise (x i).F)

include hx hm hp

theorem upper (B : ∀ i, Slice (x i).j.base) (h : ∀ i, (x i).F.Bundled (B i))
    (hb : Word Γ (fun i => (B i).generatorBits)) :
    Word Γ (fun i => packet ((x i).F.upperFrame (B i) (h i))) := by
  let j := fun i => (x i).j
  exact writePacket (d := fun i => (x i).d) (j := fun i => (B i).upperRequest (h i).full)
    (F := fun i => (x i).F.upperFrame (B i) (h i)) hx.size hx.parts.1
    (fun i => upper_pointwise (hp i) (B i) (h i))
    (reduce (j := j) hx.size (fun i => (x i).F.generators) (hx.kernel hm))
    (reduce (j := j) hx.size (fun i => (j i).cover.generators) hx.generators) hb
    (extended (j := j) hx.size B hb (fun i => (j i).left) hx.left)
    (extended (j := j) hx.size B hb (fun i => (j i).right) hx.right)

theorem direct (hw : Word Γ (fun i => (x i).F.witnessSlice.generatorBits)) :
    Word Γ (fun i => packet (x i).F.direct) :=
  upper hx hm hp (fun i => (x i).F.witnessSlice) (fun i => (x i).F.bundled_witness) hw

end GI.Quartic.OrdinaryRAM.Regular.Layers.Visible
