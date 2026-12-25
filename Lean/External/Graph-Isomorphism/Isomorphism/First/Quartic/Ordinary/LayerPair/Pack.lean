module

public import Isomorphism.First.Quartic.Ordinary.LayerPair.Fit
public import Isomorphism.First.Quartic.Ordinary.RowSource.Filter

@[expose] public section

/-!
# Preparing the second upper-layer request

The displacement of the two representatives is applied to the right
coordinate of the row reply. Its membership test is part of the
program and needs no hypothesis on the reply.
-/

namespace GI.Quartic.OrdinaryRAM.Regular.Layers.Pair

noncomputable section

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame

variable {α : Type} {Γ : Formula.Context α} {x : α → Input}

open GI.RAM.ShortRead GI.Faithful.Layer

theorem offset (hx : Given Γ x) (b : Bool)
    (hs : Word Γ (fun i => ((x i).stage b).slice.generatorBits))
    (w : ∀ i, GeneratorCoset ((x i).j.cover.group × (x i).j.cover.group))
    (hw : Word Γ (fun i => (x i).pair (w i))) :
    Scan.Table Γ (fun i => (((x i).stage b).slice.shift (w i)).val) :=
  Rows.Filter.shift (J := fun i => (x i).j.base) (fun i => ((x i).stage b).slice)
    hx.size hs w (coordinates hx w hw).2

theorem place (hx : Given Γ x) (b : Bool)
    (hs : Word Γ (fun i => ((x i).stage b).slice.generatorBits))
    (w : ∀ i, GeneratorCoset ((x i).j.cover.group × (x i).j.cover.group))
    (hw : Word Γ (fun i => (x i).pair (w i)))
    (z : ∀ i, GeneratorCoset (((x i).stage b).G (w i) × ((x i).stage b).G (w i)))
    (hz : Word Γ (fun i => Rows.reply ((x i).stage b) (w i) (some (z i)))) :
    Word Γ (fun i => (x i).pair (((x i).stage b).placeCoset (w i) (z i))) := by
  let p := fun i => Rows.value (fun g : ((x i).stage b).G (w i) => g.val.val) (z i)
  have raw : Word Γ (fun i => adjacent (p i).1 (p i).2) := hz.drop (Num.const Γ 1)
  obtain ⟨g,rep⟩ := unpack (l := fun i => (p i).1) (r := fun i => (p i).2) hx.size raw
  have hshift : Scan.Record Γ (fun i =>
      ((1 : Perm (x i).j.degree),(((x i).stage b).slice.shift (w i)).val)) :=
    ⟨Scan.Table.identity hx.size,offset hx b hs w hw⟩
  apply (Word.append g (rep.mul hshift hx.size hx.size).word).congr
  intro i
  simp only [Input.pair,Rows.value,Stage.placeCoset,translateAlong,List.map_map,p]
  rfl

theorem pack (hx : Given Γ x) (hm : ∀ i, 0 < (x i).F.m) (b : Bool)
    (hs : Word Γ (fun i => ((x i).stage b).slice.generatorBits))
    (w : ∀ i, GeneratorCoset ((x i).j.cover.group × (x i).j.cover.group))
    (hw : Word Γ (fun i => (x i).pair (w i)))
    (z : ∀ i, GeneratorCoset (((x i).stage b).G (w i) × ((x i).stage b).G (w i)))
    (hz : Word Γ (fun i => Rows.reply ((x i).stage b) (w i) (some (z i)))) :
    Word Γ (fun i => (x i).packed (((x i).stage b).pack (w i) (z i))) :=
  unpacked hx (fun i => ((x i).stage b).pack (w i) (z i))
    (fitCoset hx hm (fun i => ((x i).stage b).placeCoset (w i) (z i))
      (place hx b hs w hw z hz))

end

end GI.Quartic.OrdinaryRAM.Regular.Layers.Pair
