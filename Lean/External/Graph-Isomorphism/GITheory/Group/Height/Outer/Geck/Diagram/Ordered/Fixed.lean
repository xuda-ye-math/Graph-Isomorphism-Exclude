module

public import GITheory.Group.Height.Outer.Geck.Diagram.Ordered.Blocks
public import GITheory.Group.Height.Outer.Geck.Diagram.Action.Support
public import GITheory.Group.Height.Outer.Geck.Weyl.TwistGroup

@[expose] public section

/-!
# Fixed points in the positive subgroup

The twist acts on each absolute orbit block. Uniqueness in the ordered
product forces every factor of a fixed positive element to be fixed.
This gives the full positive part of the fixed matrix group.
-/

noncomputable section
namespace GI.Geck.Bruhat

open RootPairing
open scoped Classical

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N]
    {P : RootPairing ι ℤ M N} {b : P.Base}
    {K : Type*} [Field K]
    [Fintype ι] [P.IsReduced] {i j : ι} {g h x : Rep b K}

variable {e : ℕ} (ht : TwistedType b e) (D : Diagram b) [Finite K] (τ : RingAut K)

namespace Ordered

omit [Finite K] in
theorem block_le (O : Orb D) : orbitBlock D K O ≤ group b K :=
  iSup_le fun i => iSup_le fun _ => split_X_le b K i

theorem twist_block (O : Orb D) :
    ((orbitBlock D K O).subgroupOf (group b K)).map (D.twist τ).toMonoidHom =
      (orbitBlock D K O).subgroupOf (group b K) := by
  have he : (orbitBlock D K O).subgroupOf (group b K) =
      ⨆ i, ⨆ _ : i ∈ O.val, (frame b K i).root.subgroupOf (group b K) := by
    apply Subgroup.map_injective (group b K).subtype_injective
    rw [Subgroup.map_subgroupOf_eq_of_le (block_le D O)]
    have h : ∀ i, (frame b K i).root ≤ group b K := split_X_le b K
    simp only [Subgroup.map_iSup,Subgroup.map_subgroupOf_eq_of_le (h _),orbitBlock]
  rw [he]
  apply twist_family
  intro i hi
  apply (O.eq_iff _).mp
  refine Eq.trans ?_ ((O.eq_iff i).mpr hi)
  exact (orb_eq_iff D i _).mpr ((mem_orbit_iff D i _).mpr ⟨1,by rw [pow_one]⟩)

include ht

theorem fixed_parts (hu : g ∈ (splitDatum b K).U) (hf : g ∈ fixedGroup D τ) :
    ∃ f : Orb D → Rep b K, (∀ O, f O ∈ fixedBlock D τ O) ∧ ((blocks D).map f).prod = g := by
  obtain ⟨f,hf',rfl⟩ := exists_parts D hu
  let a : Orb D → group b K := fun O => ⟨f O,block_le D O (hf' O)⟩
  let f' : Orb D → Rep b K := fun O => (D.twist τ (a O)).val
  have hf'' : ∀ O, f' O ∈ orbitBlock D K O := by
    intro O
    change D.twist τ (a O) ∈ (orbitBlock D K O).subgroupOf (group b K)
    rw [← twist_block D τ O]
    exact ⟨a O,hf' O,rfl⟩
  have he : ((blocks D).map f').prod = ((blocks D).map f).prod := by
    have h₁ : ((blocks D).map a).prod.val = ((blocks D).map f).prod := by
      change (group b K).subtype ((blocks D).map a).prod = _
      rw [map_list_prod,List.map_map]
      rfl
    have h₂ : D.twist τ ((blocks D).map a).prod = ((blocks D).map a).prod :=
      (fixedGroup_val D τ _).mp (h₁.symm ▸ hf)
    rw [← h₁,← h₂]
    change _ = (group b K).subtype (D.twist τ ((blocks D).map a).prod)
    rw [map_list_prod,map_list_prod,List.map_map,List.map_map]
    rfl
  have hc := unique_parts ht D hf'' hf' he
  refine ⟨fun O => if b.IsPos O.rep then f O else 1,?_,?_⟩
  · intro O
    dsimp only
    split
    next hp => exact ⟨hf' O,(fixedGroup_val D τ (a O)).mpr (Subtype.ext (hc O hp))⟩
    exact (fixedBlock D τ O).one_mem
  congr 1
  exact List.map_congr_left fun O hO => by simp [(mem_blocks D O).mp hO]

end Ordered

include ht

theorem folded_U_eq :
    (foldedDatum D τ).U = (splitDatum b K).U ⊓ fixedGroup D τ := by
  apply le_antisymm (folded_U_le_fixed D τ)
  intro g hg
  obtain ⟨f,hf,he⟩ := Ordered.fixed_parts ht D τ hg.1 hg.2
  rw [← he]
  exact Ordered.product_mem_subgroup D _ _ _ fun O hO =>
    (foldedDatum D τ).X_le_U (i := O) ((Ordered.mem_blocks D O).mp hO) (hf O)

end GI.Geck.Bruhat
end
