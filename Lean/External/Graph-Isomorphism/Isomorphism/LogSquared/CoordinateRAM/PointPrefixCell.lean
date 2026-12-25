module

public import Isomorphism.LogSquared.CoordinateRAM.PointPrefixArrow

@[expose] public section

/-! # Compute each local union and the complete row of intersections -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.ShortRead GI.LogSquared.Positions GI.LogSquared.Positions.Mixed
open GI.Position.Batches GI.Position.Batches.Coupling
open GI.RAM.First.Quartic.Inflation.Affine.Mixed.Local

namespace PrefixRead

variable {G K I : α → Type} [∀ i, Group (G i)] [∀ i, Group (K i)]
    {n : α → ℕ} {U : ∀ i, (G i × K i) →* Perm (n i)}
    {F : ∀ i, ∀ p : Pair (G i × K i), p.Reply}
    {A : ∀ i, Named (G i) (I i)}
    (D : ∀ i, Prefix.Data (A i) (K i)) (k : α → ℕ)
    (c : ∀ i, Prefix.Cache (A i) (K i))
    (x : ∀ i, (A i).Frame) (w : ∀ i, G i) (j : ∀ i, I i)

theorem locals (h : Service Γ U F)
    (count : Num Γ (fun i => (Prefix.choices (A i) (D i) (x i) (w i) (j i)).length))
    (items : Word (Γ.bindFin fun i => (Prefix.choices (A i) (D i) (x i) (w i) (j i)).length)
      (fun z => Solvable.reply (U z.1)
        ((Prefix.arrow (A z.1) (D z.1) (k z.1) (c z.1) (x z.1) (j z.1)
          ((Prefix.choices (A z.1) (D z.1) (x z.1) (w z.1) (j z.1)).get z.2)).run (F z.1)))) :
    Word Γ (fun i => Solvable.reply (U i)
      ((Prefix.localPlan (A i) (D i) (k i) (c i) (x i) (w i) (j i)).run (F i))) := by
  apply (h.unionMap (fun i => Prefix.choices (A i) (D i) (x i) (w i) (j i))
    (fun i u => (Prefix.arrow (A i) (D i) (k i) (c i) (x i) (j i) u).run (F i))
    count items).congr
  intro i
  rw [Prefix.localPlan,Query.run_bind,Query.visit_run,Query.run]

theorem cell (h : Service Γ U F)
    (start : Word Γ (fun i => Solvable.reply (U i)
      (Prefix.atom (A i) (D i) (x i) none (w i))))
    (count : Num Γ (fun i => (D i).indices.length))
    (items : Word (Γ.bindFin fun i => (D i).indices.length)
      (fun z => Solvable.reply (U z.1)
        ((Prefix.localPlan (A z.1) (D z.1) (k z.1) (c z.1) (x z.1) (w z.1)
          ((D z.1).indices.get z.2)).run (F z.1)))) :
    Word Γ (fun i => Solvable.reply (U i)
      ((Prefix.cell (A i) (D i) (k i) (c i) (x i) (w i)).run (F i))) := by
  apply (h.chainMap (fun i => Prefix.atom (A i) (D i) (x i) none (w i))
    (fun i => (D i).indices)
    (fun i u => (Prefix.localPlan (A i) (D i) (k i) (c i) (x i) (w i) u).run (F i))
    start count items).congr
  intro i
  rw [Prefix.cell,Query.run_bind,Query.visit_run]

end PrefixRead

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
