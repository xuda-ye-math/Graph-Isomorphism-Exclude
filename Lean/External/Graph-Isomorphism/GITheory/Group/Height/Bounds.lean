module

public import GITheory.Group.Height.Normal
public import GITheory.Group.Height.Sections

@[expose] public section

/-!
# Existence and elementary upper bounds for weighted height

Simple prices, derived length and scaled composition mass give three
separate bounds. The resulting least level is invariant under group
isomorphism and adds subadditively over normal extensions.
-/

namespace GI.Height

open Subgroup

variable {G H : Type} [Group G] [Finite G] [Group H] [Finite H] {a b : ℕ}

namespace At

theorem derived {G : Type} [Group G] [Finite G] (hb : Subgroup.derivedSeries G b = ⊥) : At b G := by
  induction b generalizing G with
  | zero =>
    rw [Subgroup.derivedSeries_zero] at hb
    exact (zero G).mpr ⟨fun x y =>
      ((mem_bot.mp (hb ▸ mem_top x : x ∈ (⊥ : Subgroup G)))).trans
        (mem_bot.mp (hb ▸ mem_top y : y ∈ (⊥ : Subgroup G))).symm⟩
  | succ b ih =>
    let N := Subgroup.derivedSeries G b
    have : N.Normal := Subgroup.derivedSeries_normal _ _
    rw [Subgroup.derivedSeries_succ,commutator_eq_bot_iff_le_centralizer] at hb
    have : IsMulCommutative N := isMulCommutative_iff.mpr fun x y =>
      Subtype.ext (mem_centralizer_iff.mp (hb y.property) _ x.property)
    apply (Witness.abelian N _).at_succ
    apply ih
    rw [← Subgroup.map_derivedSeries_eq (QuotientGroup.mk'_surjective N),
      Subgroup.map_eq_bot_iff,QuotientGroup.ker_mk']

theorem simple (G : Type) [Group G] [Finite G] [IsSimpleGroup G] [Group.IsPerfect G] :
    At (price G) G := by
  let F : Subgroup G := ⊤
  have hp := price_pos G
  have ha : At (price G - 1 + 1) G := by
    apply Witness.at_succ (F := F)
    refine ⟨(Layer.simple G).equiv topEquiv.symm,At.top _ _,?_⟩
    intro T _ _ _ _ p hs
    let q := p.comp (topEquiv (G := G)).symm.toMonoidHom
    have hq : Function.Surjective q := hs.comp topEquiv.symm.surjective
    have he := price_congr (MulEquiv.ofBijective q ⟨Simple.injective_of_surjective q hq,hq⟩)
    exact ⟨by omega,⊤,inferInstance,At.top _ _,fun _ hd => Controls.of_mem p hd⟩
  rwa [Nat.sub_add_cancel hp] at ha

theorem scaled_mass (G : Type) [Group G] [Finite G] : At (multiplier * mass G) G := by
  rcases subsingleton_or_nontrivial G with _|_
  · exact At.subsingleton _ _
  obtain ⟨N,_,_⟩ := exists_simple_quotient G
  have hnt : N ≠ ⊤ := QuotientGroup.nontrivial_iff.mp inferInstance
  have hlt : Nat.card N < Nat.card G := by
    simpa using card_lt_of_lt (lt_top_iff_ne_top.mpr hnt)
  rw [mass.quotient N,mul_add]
  apply extension N (scaled_mass N)
  by_cases h : IsMulCommutative (G ⧸ N)
  · exact At.abelian.mono (Nat.mul_pos (by decide : 0 < multiplier) (mass.pos _))
  have := Simple.perfect_of_nonabelian h
  exact (At.simple _).mono (price_le_mass _)
termination_by Nat.card G
decreasing_by exact hlt

theorem permutation {X : Type} [Finite X] (D : Subgroup (Equiv.Perm X)) :
    At (256*multiplier*Nat.card X) D := by
  apply (scaled_mass D).mono
  have hu := mass.permutation D
  unfold multiplier
  omega

end At

open scoped Classical in
noncomputable def height (G : Type) [Group G] [Finite G] : ℕ :=
  Nat.find (show ∃ b, At b G from ⟨_,At.scaled_mass G⟩)

namespace height

theorem at_height (G : Type) [Group G] [Finite G] : At (height G) G := by
  classical
  exact Nat.find_spec (show ∃ b, At b G from ⟨_,At.scaled_mass G⟩)

theorem le_iff : height G ≤ b ↔ At b G := by
  classical
  exact ⟨fun h => (at_height G).mono h,fun h =>
    Nat.find_min' (show ∃ b, At b G from ⟨_,At.scaled_mass G⟩) h⟩

theorem congr (e : G ≃* H) : height G = height H :=
  le_antisymm (le_iff.mpr ((at_height H).equiv e.symm)) (le_iff.mpr ((at_height G).equiv e))

theorem mass_bound (G : Type) [Group G] [Finite G] : height G ≤ multiplier * mass G :=
  le_iff.mpr (At.scaled_mass G)

theorem extension (N : Subgroup G) [N.Normal] : height G ≤ height N + height (G ⧸ N) :=
  le_iff.mpr (At.extension N (at_height _) (at_height _))

theorem quotient (N : Subgroup G) [N.Normal] : height (G ⧸ N) ≤ height G :=
  le_iff.mpr ((at_height G).quotient N)

theorem derived (h : Subgroup.derivedSeries G b = ⊥) : height G ≤ b :=
  le_iff.mpr (At.derived h)

end height
end GI.Height

