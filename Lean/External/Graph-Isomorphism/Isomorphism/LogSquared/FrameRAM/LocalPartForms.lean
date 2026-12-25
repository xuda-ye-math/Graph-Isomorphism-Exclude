module

public import Isomorphism.LogSquared.FrameRAM.LocalDetectAxis

@[expose] public section

/-! # A dual list of a subspace by vanishing on a known complement -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

namespace Node
open GI.RAM.First.Quartic.LabelScheme
open scoped _root_.Classical
open GI.LogSquared.Models GI.LogSquared.Wide.Wire.CoordinatePlay.PrefixRead
open GI.RAM.ShortRead GI.LogSquared.Positions
namespace Local
open DualAxis
variable {a : α → Space} {U D : ∀ i, (a i).Flat}
  {x y : ∀ i, (a i).V} {ρ : ∀ i, (a i).Motion}
open GI.LogSquared.Wide.Wire GI.Service
variable {g h : ∀ i, (a i).G} {S : ∀ i, Subgroup (a i).G} {f : ∀ i, (a i).DualList}
open Submodule

namespace Extension
variable {F V : Type} [Field F] [AddCommGroup V] [Module F V]
  {P Q : Submodule F V} (e : IsCompl P Q)

def embed (u : Dual F P) : Dual F V := u.comp (P.projectionOnto Q e)

theorem value (u : Dual F P) (x : P) : embed e u x.val = u x := by
  rw [embed,LinearMap.comp_apply,projectionOnto_apply_left]

theorem injective : Function.Injective (embed e) := by
  intro u v h
  apply LinearMap.ext
  intro x
  rw [← value e,← value e,h]

theorem range (y : Dual F V) : y ∈ Set.range (embed e) ↔ ∀ x ∈ Q, y x = 0 := by
  constructor
  · rintro ⟨u,rfl⟩ x hx
    rw [embed,LinearMap.comp_apply,(projectionOnto_apply_eq_zero_iff e).mpr hx,map_zero]
  intro h
  refine ⟨y.comp P.subtype,?_⟩
  apply LinearMap.ext
  intro x
  have hx : x - P.projection Q e x ∈ Q := by
    rw [← projection_apply_eq_zero_iff e,map_sub,
      projection_apply_of_mem_left e (projection_apply_mem _ _),sub_self]
  have r := h _ hx
  rw [map_sub,sub_eq_zero] at r
  exact r.symm
end Extension

def Space.partTable (b : Space) (P : b.Flat) : CoverTable P :=
  Subtable.table P.subtype b.vectors P.subtype_injective

def Space.partForms (b : Space) (l : b.DualList) {P Q : b.Flat} (e : IsCompl P Q) :
    CoverTable (Dual b.F P) :=
  Subtable.table (Extension.embed e) l (Extension.injective e)
end Local

end Node

end GI.LogSquared.FrameRAM
end
