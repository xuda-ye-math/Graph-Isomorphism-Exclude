module

public import Isomorphism.First.Quartic.Ordinary.Elementary.Perfect.Auxiliary.Selection

@[expose] public section

/-!
# Returning the local kernel generators to their numbered action

A nonempty entry contributes the kernel list of the paired lift.
The subgroup membership proofs attached by recovery do not change
the order or values of the generators in this list.
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

namespace GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.Perfect

open GI.RAM GI.RAM.Formula GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.Large.Linear GI.RAM.First.Quartic.Inflation
open GI.RAM.First GI.RAM.First.Image
open scoped IsMulCommutative GI.Faithful.Layer.Slice

open GI.Abelian.Types

namespace Source

variable (u : Source)

theorem restricted_eq (l : List u.N.G) : (u.recovery.restricted l).map u.inclusion =
    (u.recovery.run l).kernel.map (Jobs.cover u.N) := by
  rw [Projection.Recovery.restricted,List.map_map]
  exact List.attach_map_val (l := (u.recovery.run l).kernel) (f := Jobs.cover u.N)

end Source

namespace Fields

variable {α : Type} {Γ : Formula.Context α} {u : α → Source} (h : Fields Γ u)

include h


theorem restricted (l : ∀ i, List (u i).N.G)
    (hl : PermList Γ (fun i => (l i).map (Jobs.cover (u i).N))) :
    PermList Γ (fun i => ((u i).recovery.restricted (l i)).map (u i).inclusion) := by
  have image := h.quotientColumn.transfer l hl
  have given : PermList Γ (fun i =>
      ((u i).recovery.run (l i)).kernel.map (Jobs.cover (u i).N)) :=
    Affine.TopOnly.Columns.kernel (fun i => Jobs.cover (u i).N)
      (fun i => (u i).projected.action) (fun i => (u i).top.rangeRestrict)
      l h.seed.degree h.basic.degree hl image
  exact Word.congr given fun i =>
    congrArg (Codec.permutation _).list.put ((u i).restricted_eq (l i)).symm

theorem local_kernel (e : ∀ i, (u i).N.Raw)
    (he : Word Γ (fun i => Solvable.reply (Jobs.cover (u i).N) (e i))) :
    PermList Γ (fun i => ((u i).recovery.kernel (e i)).map (u i).inclusion) := by
  let v := fun i => Jobs.cover (u i).N
  have hl := (Solvable.parts v e h.seed.degree he).1
  have hk := h.restricted (fun i => Solvable.generators (e i)) hl
  apply Word.congr (he.iteTop hk (PermList.empty _))
  intro i
  dsimp only
  cases e i <;> rfl

end Fields

end GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.Perfect

