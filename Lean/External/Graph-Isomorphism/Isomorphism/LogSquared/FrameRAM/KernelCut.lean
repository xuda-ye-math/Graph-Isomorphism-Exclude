module

public import Isomorphism.LogSquared.FrameRAM.CatalogParts

@[expose] public section

/-! # Restrict a generated subgroup by a small-index membership test -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

open GI.LogSquared.Wide.Wire.CoordinatePlay.PrefixRead
open Subgroup
namespace SmallMeet
open scoped _root_.Classical
variable {G : Type} [Group G]

variable (s : List G) (K : Subgroup G) (b : ℕ)
abbrev target := K.subgroupOf (listGroup s)
def raw :=
  smallGenerators (target s K) (fun x => decide (x ∈ target s K))
    (fun _ => decide_eq_true_iff) (asMembers (listGroup s) s rfl) b

def restrict := compressGenerators ((raw s K b).map (listGroup s).subtype)

theorem length {n : ℕ} (u : G →* Perm n) (hf : Function.Injective u) :
    (restrict s K b).length ≤ n*n := by
  let _ := Finite.of_injective _ hf
  simpa only [Nat.card_fin,restrict] using compressGenerators_length u hf
    ((raw s K b).map (listGroup s).subtype)

theorem cost [Finite G] (hk : K.index ≤ b) : (target s K).index ≤ b := by
  have h : K.relIndex ⊤ ≠ 0 := by rw [relIndex_top_right];exact K.index_ne_zero
  exact (relIndex_le_of_le_right (show listGroup s ≤ ⊤ from le_top) h).trans
    ((relIndex_top_right _).le.trans hk)

theorem correct [Finite G] (hk : K.index ≤ b) :
    listGroup (restrict s K b) = K ⊓ listGroup s := by
  rw [restrict,listGroup_compressGenerators,listGroup_map,raw,
    (smallGenerators_spec _ _ _ _ _ (asMembers_generated _ _ _) (cost s K b hk)).1,
    target,subgroupOf_map_subtype]

end SmallMeet

end GI.LogSquared.FrameRAM
end
