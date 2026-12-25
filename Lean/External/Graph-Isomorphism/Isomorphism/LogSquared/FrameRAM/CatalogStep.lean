module

public import Isomorphism.LogSquared.FrameRAM.CatalogTest
public import GIReduce.LogSquared.Positions.TreeLocalSize

@[expose] public section

/-! # A bounded list for one normalizer step -/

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


namespace Catalog
open scoped _root_.Classical
open GI.Supplement
variable (C : Catalog G) (s : List G) (p : ℕ)

abbrev N := GI.Supplement.nested C.K C.choice (listGroup s) p

theorem cost [Finite G] (hp : p.Prime) : (C.N s p).index ≤ Nat.card C.K := by
  let J := listGroup s
  have _ := C.normal
  have h := LocalGap.index (step_le C.K C.choice J p) (step_sup C.K C.choice J p)
  rw [GI.Supplement.step,ite_eq_left hp,relIndex,subgroupOf,comap_map_eq_self_of_injective
    J.subtype_injective] at h
  exact h

def raw :=
  smallGenerators (C.N s p) (fun x => decide (x ∈ C.N s p))
    (fun _ => decide_eq_true_iff) (asMembers (listGroup s) s rfl) C.xs.length

def update := compressGenerators ((C.raw s p).map (listGroup s).subtype)

theorem length {n : ℕ} (u : G →* Perm n) (hf : Function.Injective u) :
    (C.update s p).length ≤ n*n := by
  let _ := Finite.of_injective _ hf
  simpa only [Nat.card_fin,update] using compressGenerators_length u hf
    ((C.raw s p).map (listGroup s).subtype)

theorem cover : Nat.card C.K ≤ C.xs.length := by
  let r : C.K → ↥C.xs.toFinset := fun x => ⟨x.val,List.mem_toFinset.mpr ((C.covers x.val).mpr x.property)⟩
  apply (Nat.card_le_card_of_injective r (fun x y e => Subtype.ext (congrArg (fun z : ↥C.xs.toFinset => z.val) e))).trans
  rw [← List.toFinset_card_of_nodup C.unique]
  rw [Nat.card_eq_fintype_card,Fintype.card_coe]

theorem update_spec [Finite G] (hp : p.Prime) :
    listGroup (C.update s p) = GI.Supplement.step C.K C.choice (listGroup s) p := by
  rw [update,listGroup_compressGenerators,listGroup_map,raw,
    (smallGenerators_spec _ _ _ _ _ (asMembers_generated _ _ _)
      ((C.cost s p hp).trans C.cover)).1,GI.Supplement.step,ite_eq_left hp]

end Catalog
end LocalSylow

end GI.LogSquared.FrameRAM
end
