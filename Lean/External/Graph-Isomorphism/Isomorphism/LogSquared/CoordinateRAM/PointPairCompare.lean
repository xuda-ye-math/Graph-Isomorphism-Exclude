module

public import Isomorphism.LogSquared.CoordinateRAM.PointPairValue
public import Isomorphism.LogSquared.CoordinateRAM.PointLockFrame

@[expose] public section

/-! # Cross-site pairs pass automatically and equal sites use the displayed table -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.LogSquared.Coordinates GI.Position.Batches.Mixed
open GI.FiniteAlgebra GI.FiniteAlgebra.Transport GI.Vector.Coordinates
open GI.RAM.First.Quartic.Inflation.Affine.Mixed

namespace PointBoard
variable {x : α → PointBoard}
open GI.Position.Equalizer GI.LogSquared.Positions.Mixed.Chart
open GI.RAM.ShortRead PrefixRead RowPoints

theorem pair_compare (a : PointBoard) (v : (globalHeavy a.D).Vectors)
    (f : (globalHeavy a.D).Forms) :
    (if (a.numberAt v.1.val).val = (a.numberAt f.1.val).val then
      bit (chartPair (a.localChart v.1)
        (Roster.rank (a.vecAt v.1) v.2) (Roster.rank (a.formAt f.1) f.2))
    else 1) = bit ((globalHeavy a.D).orthogonal v f) := by
  have eq : (a.numberAt v.1.val).val = (a.numberAt f.1.val).val ↔ v.1 = f.1 := by
    rw [Fin.val_inj,numberAt,numberAt,Equiv.apply_eq_iff_eq,← Subtype.ext_iff]
  split
  · next e =>
      have h := eq.mp e
      obtain ⟨k,v⟩ := v
      obtain ⟨j,f⟩ := f
      change k = j at h
      subst j
      exact congrArg bit (propext (a.commonPair k v f))
  · next e => exact (bit_true ((globalHeavy a.D).other_site v f (mt eq.mpr e))).symm

def PairAt (Γ : Formula.Context α) (x : α → PointBoard) : Prop :=
  ∀ j : ∀ i, Heavy (x i).A (x i).w (x i).u,
    Num Γ (fun i => ((x i).numberAt (j i).val).val) →
    ∀ {k m : α → ℕ}, Num Γ k → Num Γ m →
      Num Γ (fun i => bit (chartPair ((x i).localChart (j i)) (k i) (m i)))

end PointBoard

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
