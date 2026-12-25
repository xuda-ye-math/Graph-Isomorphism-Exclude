module

public import GITheory.LogSquared.Positions.MixedKernel

@[expose] public section

/-!
# Restricting the light action preserves support and cannot enlarge a local group
-/

noncomputable section
namespace GI.LogSquared.Positions
open GI.Vector.Source Function Subgroup

namespace Mixed
open Named Movement Module GI.Position GI.Position.WreathAction
variable {G I D X U : Type} [Group G] [Group U] [Fintype I] [Fintype D] [Fintype X]
    (A : Named G I) (L : Named G D) (f : G →* Wreath U X) {s r : ℕ}

def support (H : Subgroup G) := ((slots f).support H).card

def limit (r s : ℕ) := 3*(r*s^2)

def Gap (r s : ℕ) : Prop :=
  ∀ H : Subgroup G, Group.IsPerfect H → H ≠ ⊥ →
    r ≤ A.movement H ∨ limit r s < support f H

def Control (s : ℕ) : Prop :=
  Fintype.card X ≤ 2^(s^2) ∧ (∀ x, Nat.card (localMap f x).range ≤ 2^(s^2)) ∧
    L.Observed s ∧ (∀ i, finrank (L.E i) (L.V i) ≤ 2^s) ∧
    ∀ H : Subgroup G, support f H ≤ 3*L.movement H

theorem support_map (F : Subgroup G) (H : Subgroup F) :
    support (f.comp F.subtype) H = support f (H.map F.subtype) := by
  apply congrArg Finset.card
  ext x
  rw [support_iff,support_iff]
  constructor
  · rintro ⟨g,hg,he⟩
    exact ⟨g.val,mem_map_of_mem _ hg,he⟩
  rintro ⟨_,⟨g,hg,rfl⟩,he⟩
  exact ⟨g,hg,he⟩

omit [Fintype X] in
theorem restrict_range (F : Subgroup G) (x : X) :
    (localMap (f.comp F.subtype) x).range ≤ (localMap f x).range := by
  rintro _ ⟨g,rfl⟩
  exact ⟨⟨g.val.val,g.property⟩,rfl⟩

theorem Control.subgroup [Finite G] (h : Control L f s) (F : Subgroup G) :
    Control (L.onGroup F.subtype) (f.comp F.subtype) s := by
  refine ⟨h.1,fun x => ?_,Observed.subgroup L h.2.2.1 F,h.2.2.2.1,?_⟩
  · have : Finite (localMap f x).range := Finite.of_surjective _
      (localMap f x).rangeRestrict_surjective
    exact (Nat.card_le_card_of_injective _ (inclusion_injective (restrict_range f F x))).trans
      (h.2.1 x)
  intro H
  rw [support_map]
  have hh := h.2.2.2.2 (H.map F.subtype)
  simp only [movement,along] at hh
  exact hh

theorem split (h : Control L f s) (hg : Gap A f r s) : A.SplitGap L r s := by
  intro H hH hn
  exact (hg H hH hn).imp_right fun he =>
    Nat.le_of_mul_le_mul_left ((le_of_lt he).trans (h.2.2.2.2 H)) (by decide : 0 < 3)

end Mixed

end GI.LogSquared.Positions
end

