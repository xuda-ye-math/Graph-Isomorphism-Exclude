module

public import Isomorphism.LogSquared.CoordinateRAM.PointRosterScan

@[expose] public section

/-! # Install the heavy-name stabilizer in the span service generator order -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.LogSquared.Coordinates GI.Position.Batches.Mixed
open GI.FiniteAlgebra GI.FiniteAlgebra.Transport
open GI.RAM.First.Quartic.Inflation.Affine.Mixed

namespace PointBoard
variable {x : α → PointBoard}
open GI.LogSquared.Positions.Mixed.Chart GI.Position.Batches
open GI.RAM.First.Affine.Chart GI.RAM.QuarticProjection
open GI.RAM.First.Quartic.LabelScheme GI.RAM.ShortRead
attribute [local instance] pointType ambientEq

open GI.Position.Equalizer
namespace RosterRead

open BranchPlan

theorem fixedOrder {a : PointBoard} [Fintype a.I] {w : ℕ} {d : a.BranchPlan w}
    (l : Reached d) :
    (batchList a.D d.layout a.s l.k).map l.batchAct =
      (nameGenerators a.D (rawBatch a.D l.k).subtype
        (onSupport a.D d.layout a.s l.k)).map (cut l).rawAct := by
  unfold batchList asMembers
  rw [List.map_map]
  exact (List.attach_map_val (l := onFixed a.D d.layout a.s l.k)
    (f := ⇑a.fullAction)).trans (List.map_map.trans rfl)

variable {r : α → ℕ} [∀ i, Fintype (x i).I]
    {d : ∀ i, (x i).BranchPlan (r i)} {l : ∀ i, Reached (d i)}

theorem Generators.fixed (g : Generators Γ l) (h : Names Γ x) {m : α → ℕ}
    (hm : Num Γ m) (cap : ∀ i, (x i).costNames ≤ m i) :
    PermList Γ (fun i => (batchList (x i).D (d i).layout (x i).s (l i).k).map
      (l i).batchAct) := by
  have s := scanNames h (fun i => rawBatch (x i).D (l i).k)
    (fun i => onSupport (x i).D (d i).layout (x i).s (l i).k)
    (fun i => onSupport_top (x i).D (d i).layout (x i).s (l i).k)
    (fun i => (d i).layout.slots) hm cap g.batch
  exact s.congr fun i => congrArg (Codec.permutation _).list.put (fixedOrder (l i)).symm

end RosterRead
end PointBoard

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
