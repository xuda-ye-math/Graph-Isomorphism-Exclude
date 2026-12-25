module

public import Isomorphism.LogSquared.FrameRAM.Normalize

@[expose] public section

/-! # Filter a fixed local catalog into the current subgroup -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

open Subgroup
namespace LocalSylow
variable {G : Type} [Group G]


structure Catalog (G : Type) [Group G] where
  K : Subgroup G
  normal : K.Normal
  xs : List G
  covers : ∀ x, x ∈ xs ↔ x ∈ K
  unique : xs.Nodup

namespace Catalog
open scoped _root_.Classical
variable (C : Catalog G) (J : Subgroup G)

def kept := C.xs.filter fun g => decide (g ∈ J)
theorem kept_iff (g : G) : g ∈ C.kept J ↔ g ∈ C.K ∧ g ∈ J := by
  simp [kept,C.covers]

def embed : C.K.subgroupOf J →* G := J.subtype.comp (C.K.subgroupOf J).subtype
theorem faithful : Function.Injective (C.embed J) :=
  J.subtype_injective.comp (C.K.subgroupOf J).subtype_injective

def toLocal (x : {g // g ∈ C.kept J}) : C.K.subgroupOf J :=
  ⟨⟨x.val,((C.kept_iff J _).mp x.property).2⟩,((C.kept_iff J _).mp x.property).1⟩

def rows := (C.kept J).attach.map (C.toLocal J)

theorem mapped : (C.rows J).map (C.embed J) = C.kept J := by
  rw [rows,List.map_map]
  exact (List.attach_map_val (l := C.kept J) (f := id)).trans (List.map_id _)

theorem all (x : C.K.subgroupOf J) : x ∈ C.rows J := by
  have hx : C.embed J x ∈ C.kept J := (C.kept_iff J _).mpr ⟨x.property,x.val.property⟩
  rw [← C.mapped J,List.mem_map] at hx
  obtain ⟨y,hy,e⟩ := hx
  exact C.faithful J e ▸ hy

theorem nodup : (C.rows J).Nodup := by
  apply List.Nodup.of_map (C.embed J)
  rw [C.mapped]
  exact C.unique.filter _

end Catalog
end LocalSylow

end GI.LogSquared.FrameRAM
end
