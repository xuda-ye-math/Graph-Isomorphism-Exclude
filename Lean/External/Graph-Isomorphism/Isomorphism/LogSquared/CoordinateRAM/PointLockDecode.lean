module

public import Isomorphism.LogSquared.CoordinateRAM.PointLockList

@[expose] public section

/-! # Recover a site and its local letter from a rank in the concatenated list -/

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

open GI.RAM.First.Quartic.LabelScheme

variable {I : α → Type} {V : ∀ i, I i → Type}
    (l : ∀ i, CoverTable (I i)) (t : ∀ i j, CoverTable (V i j))
    (g : ∀ i, CoverTable (Σ j, V i j))
    (e : ∀ i, (g i).rows = (l i).rows.flatMap (fun j => (t i j).rows.map (Sigma.mk j)))
    (n : Num Γ (fun i => (l i).rows.length))
    (sizes : Num (Γ.bindFin fun i => (l i).rows.length)
      (fun z => (t z.1 ((l z.1).rows.get z.2)).rows.length))
    (y : ∀ i, Σ j, V i j) (hy : Num Γ (fun i => rank (g i) (y i)))

include e n sizes hy in
theorem decode :
    Num Γ (fun i => rank (l i) (y i).1) ∧
    Num Γ (fun i => rank (t i (y i).1) (y i).2) := by
  let m := fun i => (l i).rows.length
  let a := fun z : Σ i, Fin (m i) => (l z.1).rows.get z.2
  let w := fun z => (t z.1 (a z)).rows.length
  have read (f : ∀ i, (Σ j, V i j) → ℕ)
      (hf : Num ((Γ.bindFin m).bindFin w)
        (fun z => f z.1.1 ⟨a z.1,(t z.1.1 (a z.1)).rows.get z.2⟩)) :
      Num Γ (fun i => f i (y i)) := by
    have h : Archive.Visible Γ (fun i k => ones (f i k)) (fun i => (g i).rows) := by
      apply Archive.Visible.congr _ (fun i => (e i).symm)
      apply Archive.flatMap (fun i => (l i).rows)
        (fun i j => (t i j).rows.map (Sigma.mk j)) n
      with_reducible_and_instances
        exact Archive.map (Γ := Γ.bindFin m) (f := fun z k => ones (f z.1 k))
          (fun z => (t z.1 (a z)).rows) (fun z => Sigma.mk (a z)) sizes hf.ones
    have r : Num Γ (fun i => f i ((g i).rows.get (position (g i) (y i)))) :=
      h.get (fun i => position (g i) (y i)) hy
    exact r.congr fun _ => by rw [retrieve]
  constructor
  · exact read (fun i z => rank (l i) z.1) (((Num.finIndex Γ m).liftFin w).congr
      fun z => (rank_at (l z.1.1) z.1.2).symm)
  · exact read (fun i z => rank (t i z.1) z.2) ((Num.finIndex (Γ.bindFin m) w).congr
      fun z => (rank_at (t z.1.1 (a z.1)) z.2).symm)

end Roster

end PrefixRead

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
