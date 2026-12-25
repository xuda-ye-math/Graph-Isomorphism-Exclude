module

public import Isomorphism.LogSquared.FrameRAM.SubtableRead

@[expose] public section

/-! # Translate ranks in an entire frame back to the larger alphabet -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

open GI.LogSquared.Wide.Wire.CoordinatePlay.PrefixRead GI.LogSquared.Models
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open scoped _root_.Classical

namespace Subtable
variable {U V : α → Type} {f : ∀ i, U i → V i} {v : ∀ i, CoverTable (V i)}
    {h : ∀ i, Function.Injective (f i)}

set_option maxHeartbeats 550000 in
theorem Read.translate (a : Read Γ f v h) (l : ∀ i, List (U i))
    (w : Word Γ (fun i =>
      Codec.nat.list.put ((l i).map (Roster.rank (table (f i) (v i) (h i)))))) :
    Word Γ (fun i => Codec.nat.list.put (((l i).map (f i)).map (Roster.rank (v i)))) := by
  let n := fun i => (l i).length
  have len : Num Γ n := (Roster.count w).congr fun _ => List.length_map _
  have r : Num (Γ.bindFin n) (fun z => Roster.rank (table (f z.1) (v z.1) (h z.1))
      ((l z.1).get z.2)) := by
    apply ((w.liftFin n).field ((Num.finIndex Γ n).add (Num.const _ 1))).congr
    intro z
    have e := Roster.entry ((l z.1).map (Roster.rank (table (f z.1) (v z.1) (h z.1))))
      (z.2.cast (List.length_map _).symm)
    simpa only [Fin.val_cast,List.get_eq_getElem,List.getElem_map] using e
  have e := Read.rank (Γ := Γ.bindFin n)
    (U := fun z => U z.1) (V := fun z => V z.1) (f := fun z => f z.1) (v := fun z => v z.1)
    (h := fun z => h z.1) (a.liftFin n) (fun z => (l z.1).get z.2) r
  apply (len.put.append (Restrict.map_fields_word (l := l)
    (f := fun i => Roster.rank (v i) ∘ f i) len e)).congr
  intro i
  rw [List.map_map]
  change Codec.nat.put _ ++ _ =
    Codec.nat.put ((l i).map _).length ++ fields _
  rw [List.length_map]

end Subtable

end GI.LogSquared.FrameRAM
end
