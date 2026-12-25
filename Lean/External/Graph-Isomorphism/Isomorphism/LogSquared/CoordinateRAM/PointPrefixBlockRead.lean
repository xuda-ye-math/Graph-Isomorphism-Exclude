module

public import Isomorphism.LogSquared.CoordinateRAM.PointPrefixBlockCode

@[expose] public section

/-! # Read the length and prefix sum of a chosen block -/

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

variable {l : ∀ i, CoverTable (X i)} {size : ∀ i, X i → ℕ}
    (n : Num Γ (fun i => (l i).rows.length))
    (widths : Num (Γ.bindFin fun i => (l i).rows.length)
      (fun z => size z.1 ((l z.1).rows.get z.2)))
    (a : ∀ i, X i) (ha : Num Γ (fun i => rank (l i) (a i)))

include n widths ha in
theorem block_read :
    Num Γ (fun i => size i (a i)) ∧
    Num Γ (fun i => offset (l i).rows (size i) (rank (l i) (a i))) := by
  have vis : Archive.Visible Γ (fun i j => ones (size i j)) (fun i => (l i).rows) :=
    Archive.visible n widths
  refine ⟨?_,?_⟩
  · have p : Num Γ (fun i => size i ((l i).rows.get (position (l i) (a i)))) :=
      vis.get (fun i => position (l i) (a i)) ha
    exact p.congr fun _ => by rw [retrieve]
  · let m := fun i => (l i).rows.length
    exact n.sumFin (f := fun i k =>
      if k.val < rank (l i) (a i) then size i ((l i).rows.get k) else 0)
      ((Num.finIndex Γ m).iteLt (ha.liftFin m) widths (Num.const _ 0))

end Roster

end PrefixRead

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
