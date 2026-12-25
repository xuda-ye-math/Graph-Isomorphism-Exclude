module

public import Isomorphism.LogSquared.CoordinateRAM.PointReachedSpan

@[expose] public section

/-! # Preserve the order of span generators in the eligible subgroup -/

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
open GI.LogSquared.Positions.Mixed.Chart GI.Position.Batches GI.Vector.Coordinates Module
attribute [local instance] Atlas.rightModule Atlas.rightTower pointType ambientEq

open GI.RAM.ShortRead
namespace BranchPlan

namespace Reached
variable {a : PointBoard} [Fintype a.I] {r : ℕ} {d : a.BranchPlan r}
    (l : Reached d) (u : Stored d)

abbrev allowedAction := a.fullAction.comp (l.Eligible u).subtype
variable {l u} (b : l.Hit u)

theorem Hit.gens_eq :
    b.gens.map (l.allowedAction u) = b.c.generators.map l.batchAct := by
  unfold Hit.gens spanList asMembers
  rw [List.map_map]
  exact (List.attach_map_val (l := b.c.generators.map (a.batchMap l.k))
    (f := ⇑a.fullAction)).trans (List.map_map.trans rfl)

end Reached

variable {r : α → ℕ} [∀ i, Fintype (x i).I] {d : ∀ i, (x i).BranchPlan (r i)}
    {u : ∀ i, Stored (d i)} {l : ∀ i, Reached (d i)}
    (b : ∀ i, (l i).Hit (u i))

structure Aligned (Γ : Formula.Context α) : Prop where
  gens : PermList Γ (fun i => (b i).gens.map ((l i).allowedAction (u i)))
  pivot : Scan.Table Γ (fun i => (x i).fullAction (b i).start.m.val)

theorem aligned (h : Lengths Γ x)
    (w : Word Γ (fun i => Solvable.reply (l i).batchAct ((l i).spanAnswer (u i)))) :
    Aligned b Γ := by
  have q : Word Γ (fun i => Pullback.coset (l i).batchAct (b i).c) := by
    apply (Pullback.content (fun i => (l i).batchAct)
      (fun i => (l i).spanAnswer (u i)) h.total w).congr
    intro i
    exact congrArg (Pullback.coset (l i).batchAct) (by rw [(b i).ok]; rfl)
  obtain ⟨s,t⟩ := Pullback.parts (fun i => (l i).batchAct) (fun i => (b i).c) h.total q
  exact ⟨s.congr fun i => congrArg (Codec.permutation _).list.put (b i).gens_eq.symm,t⟩

end BranchPlan

end PointBoard

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
