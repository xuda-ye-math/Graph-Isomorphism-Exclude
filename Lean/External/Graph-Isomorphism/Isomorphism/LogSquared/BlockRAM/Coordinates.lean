module

public import GIReduce.Bound.Enumeration.Ordinary.Cells
public import GIReduce.Bound.Enumeration.Ordinary.Actions
public import Isomorphism.LogSquared.BlockRAM.Blocks

@[expose] public section

/-!
# Restricting the supplied coordinates

A block keeps all the tests and projects every spanning row. The
permutation representation of a stabilizer element is unchanged.
-/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 3600
set_option maxHeartbeats 850000

namespace GI.Quartic.Large.Linear.Jobs.VectorRAM.WideSplit

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.Faithful.Ordinary.Frame.Enumeration GI.Tasks
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular
open GI.Quartic.OrdinaryRAM.Regular.Layers
open scoped IsMulCommutative GI.Faithful.Layer.Slice

open GI.RAM.Quartic.Elimination Presentation

namespace Scene

variable (x : Scene)

variable (i : x.I)

open GI.Vector.Affine.Frame.VectorPair (record)

theorem block_value (v : x.S.W i) : record (x.F i) v = record x.N v.val := by
  simp only [record,F,GI.Vector.Homogeneous.Relative.blockFrame,
    GI.Vector.Homogeneous.Relative.blockCoords]
  erw [List.map_map]
  rfl

theorem block_basis : Codec.nat.list.list.put (linearRows (x.F i) id) =
    Presentation.encoded x.parent (x.S.cut i) := by
  simp only [linearRows,record,F,GI.Vector.Homogeneous.Relative.blockFrame,GI.Vector.Homogeneous.Relative.blockCoords,
    Presentation.encoded,GI.RAM.Quartic.Elimination.rows,List.map_map]
  exact congrArg Codec.nat.list.list.put (List.map_congr_left
    (fun v _ => x.block_value i (x.S.column i v)))

theorem block_action (g : x.A.fix x.S i) :
    Codec.nat.list.list.put (linearRows (x.F i) ((x.F i).action.act g)) =
      Presentation.encoded x.parent (x.rightMatrix i g.val) := by
  simp only [linearRows,record,F,GI.Vector.Homogeneous.Relative.blockFrame,
    GI.Vector.Homogeneous.Relative.blockCoords,Presentation.encoded,
    GI.RAM.Quartic.Elimination.rows,List.map_map]
  exact congrArg Codec.nat.list.list.put (List.map_congr_left
    (fun v _ => x.block_value i ((x.F i).action.act g (x.S.column i v))))

theorem wanted (j : x.I) : (x.A.right x.S i j x.pair).val =
    x.S.cut i (x.N.action.act (x.A.align x.S i j)⁻¹ x.pair.target) := by
  rw [← x.A.acts,map_inv]
  rfl

end Scene

namespace Input

variable {α β : Type} {Γ : Formula.Context α} {x : α → Scene} (h : Input Γ x)

include h

variable (i : ∀ a, (x a).I) (hi : Num Γ (fun a => (i a).val))

include hi

theorem blockAction (g : ∀ a, (x a).A.fix (x a).S (i a))
    (hg : Scan.Table Γ (fun a => cover ((x a).F (i a)) (g a))) :
    Word Γ (fun a => Codec.nat.list.list.put
      (linearRows ((x a).F (i a)) (((x a).F (i a)).action.act (g a)))) := by
  have hm := matrix h.data (fun a => (g a).val) hg
  have hf := product h.data (fun a => (x a).N.action.act (g a).val)
    (fun a => (x a).S.cut (i a)) hm (h.cut i hi)
  exact hf.congr (fun a => ((x a).block_action (i a) (g a)).symm)

theorem blockEntry (g : ∀ a, (x a).A.fix (x a).S (i a))
    (hg : Scan.Table Γ (fun a => cover ((x a).F (i a)) (g a))) :
    Word Γ (fun a => (rowCodec (x a).parent.n (x a).parent.w (x a).parent.v).put
      (generator ((x a).F (i a)) ((x a).relative (i a)) (g a))) := by
  have ht := hom h.data (fun a => (x a).A.output) h.data.topDegree h.data.columns.tops
    (fun a => (g a).val) hg
  have hl := hom h.data (fun a => (x a).A.localPart) h.data.support h.data.columns.locals
    (fun a => (g a).val) hg
  exact Word.append hg (Word.append ht (Word.append hl (h.blockAction i hi g hg)))

theorem blockEntries :
    Word Γ (fun a => (rowCodec (x a).parent.n (x a).parent.w (x a).parent.v).list.put
      (((x a).F (i a)).gens.map (generator ((x a).F (i a)) ((x a).relative (i a))))) := by
  let n := fun a => ((x a).F (i a)).gens.length
  have hh := h.liftFin n
  apply Jobs.Transport.Cursor.pack
    (c := fun a => rowCodec (x a).parent.n (x a).parent.w (x a).parent.v)
    (fun a => ((x a).F (i a)).gens)
    (fun a => generator ((x a).F (i a)) ((x a).relative (i a))) (h.genCount i hi)
  have hg := Atom.Probe.get (Γ := Γ.bindFin n) (l := fun z => ((x z.1).F (i z.1)).gens)
    (f := fun z => cover ((x z.1).F (i z.1))) ((h.blockGenerators i hi).liftFin n)
    hh.data.degree (i := Sigma.snd) (Num.finIndex Γ n)
  exact hh.blockEntry (fun z => i z.1) (hi.liftFin n)
    (fun z => ((x z.1).F (i z.1)).gens.get z.2) hg

end Input

end GI.Quartic.Large.Linear.Jobs.VectorRAM.WideSplit
end
