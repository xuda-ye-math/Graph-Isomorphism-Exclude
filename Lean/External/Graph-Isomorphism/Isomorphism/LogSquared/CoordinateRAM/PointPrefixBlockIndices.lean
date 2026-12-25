module

public import Isomorphism.LogSquared.CoordinateRAM.PointPrefixBlockRead

@[expose] public section

/-! # Generate all global ranks in a selected block -/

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

variable {I : α → Type} {V : ∀ i, I i → Type}
theorem block_indices (l : ∀ i, CoverTable (I i)) (t : ∀ i j, CoverTable (V i j))
    (g : ∀ i, CoverTable (Σ j, V i j))
    (e : ∀ i, (g i).rows = (l i).rows.flatMap (fun j => (t i j).rows.map (Sigma.mk j)))
    (n : Num Γ (fun i => (l i).rows.length))
    (widths : Num (Γ.bindFin fun i => (l i).rows.length)
      (fun z => (t z.1 ((l z.1).rows.get z.2)).rows.length))
    (a : ∀ i, I i) (ha : Num Γ (fun i => rank (l i) (a i))) :
    Num Γ (fun i => (t i (a i)).rows.length) ∧
    Num (Γ.bindFin fun i => (t i (a i)).rows.length)
      (fun z => rank (g z.1) ⟨a z.1, (t z.1 (a z.1)).rows.get z.2⟩) := by
  obtain ⟨c,b⟩ := block_read (l := l) (size := fun i j => (t i j).rows.length) n widths a ha
  let m := fun i => (t i (a i)).rows.length
  exact ⟨c,((b.liftFin m).add (Num.finIndex Γ m)).congr
    fun z => (block_code (l z.1) (t z.1) (g z.1) (e z.1) (a z.1) z.2).symm⟩

end Roster

end PrefixRead

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
