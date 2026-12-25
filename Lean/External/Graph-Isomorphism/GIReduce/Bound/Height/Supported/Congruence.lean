module

public import GITheory.Group.Height.Alignment.Transport
public import GITheory.Group.Services.Factors

@[expose] public section

/-!
# Changing the representation of a marked projection

The projection seen as an actual subgroup of a permutation action is
isomorphic to the quotient used by the row solver. Transport the
supported block, its centralizer quotient and all cost data across
this isomorphism.
-/

namespace GI.Faithful.Ordinary.Frame.Supported

open GI.Height GI.Height.Alignment Subgroup

variable {A B : Type} [Group A] [Group B] (e : A ≃* B) (b : Block A)

theorem centralizer_image (W : Subgroup A) :
    (centralizer (W : Set A)).map e.toMonoidHom =
      centralizer (W.map e.toMonoidHom : Set B) := by
  apply le_antisymm (map_centralizer_le_centralizer_image _ _)
  intro x hx
  obtain ⟨y,rfl⟩ := e.surjective x
  refine ⟨y,mem_centralizer_iff.mpr ?_,rfl⟩
  intro z hz
  apply e.injective
  rw [map_mul,map_mul]
  exact mem_centralizer_iff.mp hx (e z) (mem_map_of_mem _ hz)

theorem nonzero (h : b.W.map e.toMonoidHom ≠ ⊥) : b.W ≠ ⊥ :=
  fun he => h (by rw [he,Subgroup.map_bot])

def carry : Block B where
  W := b.W.map e.toMonoidHom
  normal := b.normal.map e.toMonoidHom e.surjective
  centerless := by
    have he := map_center_eq (b.W.equivMapOfInjective e.toMonoidHom e.injective)
    rw [b.centerless,Subgroup.map_bot] at he
    exact he.symm
  minimal h := (b.minimal (nonzero e b h)).map_equiv e

noncomputable def mainEquiv : Main b.W ≃* Main (carry e b).W :=
  QuotientGroup.congr _ _ e (centralizer_image e b.W)

variable [Finite A] [Finite B] {Φ : ℝ} {j : ℕ}

theorem carry_cost (h : b.Cost Φ) : (carry e b).Cost Φ where
  remainder hn := by
    let a : A ⧸ b.W ≃* B ⧸ (carry e b).W := QuotientGroup.congr _ _ e rfl
    rw [← potential.congr a]
    exact h.remainder a.symm.injective.nontrivial
  height hn := by
    rw [← height.congr e,← height.congr (mainEquiv e b)]
    exact h.height (nonzero e b hn)
  ratio hn := by
    rw [← mass.congr e,← mass.congr (mainEquiv e b)]
    exact h.ratio (nonzero e b hn)

include e in
theorem transport (h : Available A j Φ) : Available B j Φ := by
  obtain ⟨b,hb,hc⟩ := h
  refine ⟨carry e b,?_,carry_cost e b hc⟩
  change b.W.map e.toMonoidHom = _
  rw [hb,cut_congr e]

end GI.Faithful.Ordinary.Frame.Supported
