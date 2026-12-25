module

public import Isomorphism.LogSquared.CoordinateRAM.PointPrefixEvaluate

@[expose] public section

/-! # Encode the two lists of a frame by ranks in the displayed vector and dual alphabets -/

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

variable {β : Type} {Δ : Formula.Context β} {e : β → α} {a : α → Deck}

open GI.LogSquared.Models
open scoped _root_.Classical

namespace Roster
variable {Y Z : Type} (v : CoverTable Y) (f : CoverTable Z)

def rank (y : Y) : ℕ := v.rows.idxOf y

theorem rank_inj : Function.Injective (rank v) :=
  fun y _ => (List.idxOf_inj (v.all y)).mp

theorem rank_at (j : Fin v.rows.length) : rank v (v.rows.get j) = j.val := by
  let k : Fin v.rows.length := ⟨rank v (v.rows.get j),List.idxOf_lt_length_of_mem (v.all (v.rows.get j))⟩
  have e : v.rows.get k = v.rows.get j := List.idxOf_get k.isLt
  exact congrArg Fin.val (v.unique.get_inj_iff.mp e)

abbrev codec := Codec.nat.list.pair Codec.nat.list

def stamp (x : List Y × List Z) :=
  codec.put (x.1.map (rank v),x.2.map (rank f))

theorem stamp_inj : Function.Injective (stamp v f) := by
  intro x y eq
  obtain ⟨h,g⟩ := Prod.mk.inj (codec.injective eq)
  exact Prod.ext (List.map_injective_iff.mpr (rank_inj v) h)
    (List.map_injective_iff.mpr (rank_inj f) g)

end Roster

end PrefixRead

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
