module

public import GITheory.Group.Simple.Alternating.Support.Majority

@[expose] public section

/-!
# Fixing the active letters suffices
-/

namespace GI.Simple.Support

open Equiv GI.Alternating

variable {X : Type*} [Fintype X] [DecidableEq X] (U : Subgroup (alternatingGroup X))
    [DecidablePred (· ∈ U)]

theorem inactive_group : onLetters (active U)ᶜ ≤ U := by
  let s := (active U)ᶜ
  change (alternatingGroup.ofSubtype s).range ≤ U
  rw [← Subgroup.map_top,Subgroup.map_le_iff_le_comap,
    ← alternatingGroup.closure_isThreeCycles_eq_top,Subgroup.closure_le]
  intro g hg
  have ht : g.val.IsThreeCycle := hg
  obtain ⟨a,ha⟩ := Finset.card_pos.mp (show 0 < g.val.support.card by rw [ht.card_support]; decide)
  have he := ht.eq_swap_mul_swap_iff_mem_support.mpr ha
  have h₁ := Perm.mem_support.mp ha
  have h₂ := Perm.mem_support.mp (Perm.apply_mem_support.mpr ha)
  have h₃ : a ≠ g.val (g.val a) := by
    intro hh
    apply ht.ne_one
    exact he.trans (by rw [← hh,swap_comm a (g.val a),swap_mul_self])
  have hi (x : s) : x.val ∉ active U := Finset.mem_compl.mp x.property
  have hm := triple_inactive U (hi (g.val a)) (hi a) (hi (g.val (g.val a)))
    (fun h => h₁ (Subtype.ext h)) (fun h => h₂ (Subtype.ext h.symm)) (fun h => h₃ (Subtype.ext h))
  apply (Subgroup.mem_map_iff_mem (alternatingGroup X).subtype_injective).mp
  change Perm.ofSubtype g.val ∈ U.map (alternatingGroup X).subtype
  rw [he,map_mul,Perm.ofSubtype_swap_eq,Perm.ofSubtype_swap_eq,swap_comm a.val]
  exact hm.2.2.2

theorem fix_mem (g : alternatingGroup X) (h : ∀ x ∈ active U, g.val x = x) : g ∈ U := by
  apply inactive_group U
  apply mem_onLetters.mpr
  intro x hx
  exact Finset.mem_compl.mpr fun hm => (Perm.mem_support.mp hx) (h x hm)

end GI.Simple.Support
