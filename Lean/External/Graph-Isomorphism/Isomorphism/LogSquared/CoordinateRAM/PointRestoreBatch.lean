module

public import Isomorphism.LogSquared.CoordinateRAM.PointRestoreImage

@[expose] public section

/-! # Collect the ordered image matrices for the supplied generators -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.Position.Batches GI.RAM.First.Quartic.Inflation.Affine.Mixed
namespace PointBoard.Correction

open GI.RAM.Quartic

variable {q : α → LinearRAM.Job}

theorem batch (hn : Num Γ (fun i => (q i).N.gens.length))
    (ha : Word (Γ.bindFin fun i => (q i).N.gens.length) (fun z =>
      (q z.1).rows ((q z.1).images ((q z.1).N.gens.get z.2)))) :
    Word Γ (fun i => (q i).matrices) := by
  have ht := Restrict.flatMap_word (l := fun i => (q i).N.gens)
    (f := fun i g => (q i).rows ((q i).images g)) hn ha
  apply (hn.put.append ht).congr
  intro i
  let f := fun a => ((q i).images a).map (q i).values
  change _ = Codec.nat.put ((q i).N.gens.map f).length ++
    ((q i).N.gens.map f).flatMap Codec.nat.list.list.put
  rw [List.length_map,List.flatMap_map]
  rfl

end PointBoard.Correction

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
