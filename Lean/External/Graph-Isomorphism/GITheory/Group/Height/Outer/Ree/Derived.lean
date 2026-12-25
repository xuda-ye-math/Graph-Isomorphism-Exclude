module

public import GITheory.Group.Ree.Action.Flag.Normalizer
public import GITheory.Group.Ree.Action.Coordinates.Power
public import GITheory.Group.Ree.Action.Coordinates.Generate
public import GITheory.Group.Height.Outer.Opposite.Sylow
public import GITheory.Group.Height.Outer.Ree.Kernel.Bound
public import GITheory.Group.Simple.Alternating.Outer

@[expose] public section

/-!
# The outer group of a small Ree group over a field of order at least 27

Normalize the translation group and the torus using the intrinsic
normalizer. The fourth derived subgroup fixes both pointwise. The
torus is self-centralizing and the Weyl element inverts it, so one
further derived step fixes the final generator.
-/

namespace GI.Ree

open GI.Height.OuterBudget GI.Simple

variable {F : Type*} [Field F] [CharP F 3] [Finite F] {π : F ≃+* F}

theorem torus_coprime (π : F ≃+* F) : ¬ 3 ∣ Nat.card (H π) := by
  rw [H_card]
  have hp : 3 ∣ Nat.card F := by
    let := Fintype.ofFinite F
    rw [Nat.card_eq_fintype_card]
    exact (CharP.cast_eq_zero_iff F 3 _).mp (Nat.cast_card_eq_zero F)
  have hn : 0 < Nat.card F := Nat.card_pos
  omega

theorem outer_derived (hπ : Twist π) (hq : 27 ≤ Nat.card F) :
    Subgroup.derivedSeries (Outer (group π)) 5 = ⊥ := by
  have := H_cyclic π
  exact Opposite.weyl_outer (U_isPGroup hπ) (torus_coprime π) (normalizer_U hπ)
    (by decide : 1 ≤ 4) (SmallRee.kernel hπ) (weyl_inverts π) (centralizer_H_le hπ hq)
    (generation hπ)

end GI.Ree

namespace GI.Simple

universe v

variable {T : Type*} [Group T]

theorem SmallRee.small_or_derived (h : SmallRee.{_,v} T) :
    Nat.card T ≤ 3^49 ∨ Subgroup.derivedSeries (Outer T) 5 = ⊥ := by
  obtain ⟨m,F,_,_,_,hq,⟨e⟩⟩ := h
  by_cases hm : m = 0
  · subst m
    left
    rw [← Nat.card_congr e.toEquiv]
    exact (Ree.order _).trans (Nat.pow_le_pow_left hq.le _)
  have hs : 27 ≤ Nat.card F := by
    rw [hq]
    exact Nat.pow_le_pow_right (by decide : 0 < 3) (show 3 ≤ 2*m+1 by omega)
  right
  rw [← Subgroup.map_derivedSeries_eq (f := (outerCongr e).toMonoidHom) (outerCongr e).surjective,
    Ree.outer_derived (Ree.iterate_twist m hq) hs,Subgroup.map_bot]

theorem SmallRee.outer_derived (h : SmallRee.{_,v} T) (hn : 3^49 < Nat.card T) :
    Subgroup.derivedSeries (Outer T) 5 = ⊥ :=
  h.small_or_derived.resolve_left hn.not_ge

theorem SmallRee.outer_solvable (h : SmallRee.{_,v} T) (hn : 3^49 < Nat.card T) :
    Group.IsSolvable (Outer T) :=
  (Group.isSolvable_def _).mpr ⟨5,h.outer_derived hn⟩

end GI.Simple
