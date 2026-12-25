module

public import Isomorphism.LogSquared.CoordinateRAM.PointLightBatch

@[expose] public section

/-! # Identify unmarked colors by the origins of their orbit representatives -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.LogSquared.Coordinates GI.LogSquared.Coordinates.Native
open GI.FiniteAlgebra GI.Vector.Coordinates GI.Vector.Source GI.Vector.Affine
open GI.LogSquared.Models
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open RowPoints
open scoped _root_.Classical

namespace PositionTape


open GI.RAM.Quartic
open GI.Position.Equalizer
namespace Branch
variable {b : α → Branch}


variable (v : Branch)

theorem block_exists (x : v.z.Row) (h : v.z.tag x = 0) :
    ∃ a : v.Block, x = Sum.inl a := by
  cases x with
  | inl a => exact ⟨a,rfl⟩
  | inr a => exact (Nat.succ_ne_zero _ h).elim

private theorem key {A B C D : Type} (f : A ↪ B) (g : B ↪ C) (x y : A) :
    Sum.inl (β := D) x = Sum.inl y ↔ g (f x) = g (f y) := by
  rw [Sum.inl.injEq,g.injective.eq_iff,f.injective.eq_iff]

set_option maxHeartbeats 650000 in
theorem block_color (a b : v.Block) :
    v.board.A.color (Sum.inl a) = v.board.A.color (Sum.inl b) ↔
      v.origin (v.representative a) = v.origin (v.representative b) := by
  change Sum.inl (β := Atoms.Key v.z.R.labels) (v.D.kind a) = Sum.inl (v.D.kind b) ↔
    v.origin (v.D.embed (v.D.kind a)) = v.origin (v.D.embed (v.D.kind b))
  with_reducible_and_instances
    exact @key v.D.Rep v.Block v.z.C.activeSlots (Atoms.Key v.z.R.labels)
      v.D.embed v.origin (v.D.kind a) (v.D.kind b)

theorem block_site {x : ∀ i, (b i).z.Row}
    (s : Site Γ (fun i => (b i).z) x) (h : ∀ i, (b i).z.tag (x i) = 0) :
    ∃ a : ∀ i, (b i).Block, (∀ i, x i = Sum.inl (a i)) ∧
      Spectral.At Γ (fun i => (b i).z.slots) (fun i => (b i).origin (a i)) := by
  choose a ha using fun i => (b i).block_exists (x i) (h i)
  refine ⟨a,ha,?_⟩
  obtain ⟨j,hj,ej⟩ := s.slot
  exact ⟨j,hj,fun i => (ej i).trans (congrArg (b i).z.origin (ha i))⟩

end Branch
end PositionTape

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
