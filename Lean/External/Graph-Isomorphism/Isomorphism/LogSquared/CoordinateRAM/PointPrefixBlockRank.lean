module

public import Isomorphism.LogSquared.CoordinateRAM.PointPrefixOffset

@[expose] public section

/-! # Translate local alphabet ranks into global frame ranks -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.ShortRead GI.LogSquared.Positions GI.LogSquared.Positions.Mixed
open GI.Position.Batches GI.Position.Batches.Coupling
open GI.RAM.First.Quartic.Inflation.Affine.Mixed

namespace PrefixRead

open GI.LogSquared.Models
namespace Roster
variable {X Y : α → Type} {v : ∀ i, CoverTable (X i)} {f : ∀ i, CoverTable (Y i)}
    {x : ∀ i, List (X i) × List (Y i)}

variable {I : Type} {V : I → Type}
open scoped _root_.Classical

def position {T : Type} (w : CoverTable T) (a : T) : Fin w.rows.length :=
  ⟨rank w a,List.idxOf_lt_length_of_mem (w.all a)⟩

theorem retrieve {T : Type} (w : CoverTable T) (a : T) :
    w.rows.get (position w a) = a := List.idxOf_get (position w a).isLt

theorem block_get (l : CoverTable I) (t : ∀ i, CoverTable (V i)) (g : CoverTable (Σ i, V i))
    (e : g.rows = l.rows.flatMap (fun i => (t i).rows.map (Sigma.mk i)))
    (k : Fin l.rows.length) (s : Fin (t (l.rows.get k)).rows.length) :
    rank g ⟨l.rows.get k,(t (l.rows.get k)).rows.get s⟩ =
      offset l.rows (fun i => (t i).rows.length) k.val + s.val := by
  let u := fun i => (t i).rows.map (Sigma.mk i)
  let j : Fin (u (l.rows.get k)).length := ⟨s.val,by simpa only [u,List.length_map] using s.isLt⟩
  obtain ⟨b,h⟩ := flat_entry u l.rows k j
  let m : Fin g.rows.length := ⟨_,by rw [e]; exact b⟩
  have f : g.rows.get m = Sigma.mk (l.rows.get k) ((t (l.rows.get k)).rows.get s) := by
    rw [List.get_eq_getElem]
    simp only [m,e]
    rw [h]
    simp only [u,List.get_eq_getElem,List.getElem_map,j]
  rw [← f,rank_at]
  simp only [m,u,List.length_map,j]

end Roster

end PrefixRead

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
