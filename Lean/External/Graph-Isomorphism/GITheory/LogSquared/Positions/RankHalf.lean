module

public import GITheory.LogSquared.Positions.RankInduction
public import GITheory.LogSquared.Positions.AbelianCenter

@[expose] public section

/-!
# Deleting a coordinate whose kernel acts reducibly
-/

noncomputable section
namespace GI.LogSquared.Positions
open GI.Vector.Source Function Subgroup

open Module
open scoped GI.Linear
variable {E V : Type} [Field E] [AddCommGroup V] [Module E V]
    {J : Subgroup (V ≃ₗ[E] V)} {c w : ℕ}

namespace Test.Constituent
variable [Finite V] {N : Subgroup J} [N.Normal] {U : Submodule E V}
    (h : Constituent N U)

include h in
theorem half (hi : Linear.Irreducible J.subtype) (ht : U ≠ ⊤) :
    2 * finrank E U ≤ finrank E V := by
  let _ : FiniteDimensional E V := Module.Finite.of_finite
  have hf : ¬ ∀ g : J, ∀ x ∈ U, g.val x ∈ U :=
    fun hm => ht ((hi.invariant U hm).resolve_left h.nonzero)
  push Not at hf
  obtain ⟨g,x,hx,hgx⟩ := hf
  let W := U.comap g.val.toLinearMap
  have hd : U ⊓ W = ⊥ := by
    by_contra hne
    have hs : StableFor N (U ⊓ W) := by
      intro a ha v hv
      refine ⟨h.stable a ha v hv.1,?_⟩
      have hy := h.stable _ (‹N.Normal›.conj_mem _ ha g) (g.val v) hv.2
      change g.val (a.val (g.val.symm (g.val v))) ∈ U at hy
      rwa [g.val.symm_apply_apply] at hy
    exact hgx (h.minimal _ inf_le_left hne hs hx).2
  have he : finrank E U = finrank E W := by
    have e := (g.val.symm.submoduleMap U).finrank_eq
    rw [Submodule.map_equiv_eq_comap_symm] at e
    exact e
  have hd' := U.finrank_sup_add_finrank_inf_eq W
  rw [Submodule.finrank_eq_zero.mpr hd,← he] at hd'
  have hle := (U ⊔ W : Submodule E V).finrank_le
  omega

end Test.Constituent

namespace NormalProfiles
variable [Finite V] (h : NormalProfiles J c w) (hi : Linear.Primitive J)
include hi h

theorem half (N : Subgroup J) [N.Normal]
    (hn : ¬ IsMulCommutative (centralizer (N : Set J))) :
    ∃ s, 2*s ≤ finrank E V ∧ ProfileBound N s c w := by
  have := hi.1.nontrivial
  have hf : ¬ Linear.Irreducible (J.subtype.comp N.subtype) :=
    fun he => hn (Test.irreducible_centralizer N he)
  have ht : N ≠ ⊤ := by
    rintro rfl
    exact hf ⟨hi.1.nontrivial,fun U hu =>
      hi.1.invariant U (fun g => hu ⟨g,mem_top _⟩)⟩
  obtain ⟨U,_,hu⟩ := Test.constituent_below N ⊤
    (fun _ _ _ _ => Submodule.mem_top) top_ne_bot
  have hd : U ≠ ⊤ := by
    intro he
    apply hf
    refine ⟨hi.1.nontrivial,fun W hw => ?_⟩
    by_cases hb : W = ⊥
    · exact Or.inl hb
    exact Or.inr (top_unique (he.symm.le.trans
      (hu.minimal W (he.symm ▸ le_top) hb (fun a ha => hw ⟨a,ha⟩))))
  exact ⟨_,hu.half hi.1 hd,h N ht U hu⟩

end NormalProfiles

end GI.LogSquared.Positions
end

