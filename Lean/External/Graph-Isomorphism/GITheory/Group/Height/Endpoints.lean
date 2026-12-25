module

public import GITheory.Group.Height.Formula

@[expose] public section

/-!
# Exact heights of products and simple groups

The last nontrivial residual is a characteristic witness. Computing
its successor requires only the previous residuals.
-/

namespace GI.Height

open Subgroup

variable {G : Type} [Group G] [Finite G] {j : ℕ}

theorem residual.ends : residual j G = ⊥ ↔ height G ≤ j :=
  residual.bot.trans height.le_iff.symm

theorem height.zero (G : Type) [Group G] [Finite G] :
    height G = 0 ↔ Subsingleton G := by
  rw [← Nat.le_zero,le_iff,At.zero]

theorem height.positive (G : Type) [Group G] [Finite G] [Nontrivial G] :
    0 < height G :=
  Nat.pos_of_ne_zero fun h => not_subsingleton G ((zero G).mp h)

theorem residual.last (G : Type) [Group G] [Finite G] [Nontrivial G] :
    let F := residual (height G - 1) G
    F.Characteristic ∧ F ≠ ⊥ ∧ Witness (height G - 1) F ∧
      height (G ⧸ F) < height G := by
  have hp := height.positive G
  have hn : residual (height G - 1) G ≠ ⊥ := fun h =>
    (Nat.sub_lt hp (by decide : 0 < 1)).not_ge (ends.mp h)
  exact ⟨inferInstance,hn,witness (height.le_iff.mp (by omega)),
    lt_of_le_of_lt (height.le_iff.mpr (quotient _ _)) (by omega)⟩

theorem height.simple (G : Type) [Group G] [Finite G] [IsSimpleGroup G] [Group.IsPerfect G] :
    height G = price G := by
  apply le_antisymm (le_iff.mpr (At.simple _))
  obtain ⟨_,hn,hw,_⟩ := residual.last G
  let F := residual (height G - 1) G
  have he : F = ⊤ := (inferInstance : F.Normal).eq_bot_or_eq_top.resolve_left hn
  let e : F ≃* G := (MulEquiv.subgroupCongr he).trans Subgroup.topEquiv
  have hd := (hw.2.2 G e.toMonoidHom e.surjective).1
  have := positive G
  omega

theorem height.pi {I : Type} [Fintype I] (H : I → Type) [∀ i, Group (H i)]
    [∀ i, Finite (H i)] :
    height (∀ i, H i) = Finset.univ.sup (fun i => height (H i)) := by
  classical
  apply le_antisymm
  · exact le_iff.mpr (At.pi fun i =>
      le_iff.mp (Finset.le_sup (f := fun i => height (H i)) (Finset.mem_univ i)))
  apply Finset.sup_le
  exact fun i _ => le_iff.mpr ((at_height _).image (Pi.evalMonoidHom H i)
    (fun y => ⟨Function.update 1 i y,by simp⟩))

end GI.Height
