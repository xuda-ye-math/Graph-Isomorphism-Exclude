module

public import GITheory.LogSquared.Positions.RankAxes

@[expose] public section

/-!
# Multiplicity bounds for both kinds of central quotient
-/

noncomputable section
namespace GI.LogSquared.Positions
open GI.Vector.Source Function Subgroup

namespace RankLayer
open scoped commutatorElement

variable {G Q R : Type} [Group G] [Group Q] [Ring R]
    (π : G →* Q) (hπ : Surjective π) (hk : π.ker = center G)
    (D : Type) [Field D] [Algebra D R] [Module.Finite D R]
    (φ : G →* R) (hφ : Injective φ)
    (hu : ∀ u v, u ∈ center G → v ∈ center G → u ≠ v →
      ∀ x : R, φ u * x = φ v * x → x = 0)

include hk in
theorem distinguish (g k : G) (hne : π g ≠ π k) :
    ∃ a : G, ⁅a,g⁆ ≠ ⁅a,k⁆ := by
  by_contra! hall
  apply hne
  have hc : g⁻¹*k ∈ center G := by
    refine mem_center_iff.mpr fun a => ?_
    calc
      _ = g⁻¹ * (⁅a,g⁆⁻¹ * ⁅a,k⁆) * k * a := by
        simp only [commutatorElement_def]
        group
      _ = _ := by rw [hall a]; group
  rw [← hk,MonoidHom.mem_ker,map_mul,map_inv,inv_mul_eq_one] at hc
  exact hc

include hk hπ hu in
theorem abelian_bound [Finite Q] [IsMulCommutative Q] [Nontrivial R] :
    Nat.card Q ≤ Module.finrank D R := by
  choose g hg using hπ
  have hz (a : G) (i : Q) : ⁅a,g i⁆ ∈ center G := by
    rw [← hk,MonoidHom.mem_ker,commutatorElement_def,map_mul,map_mul,map_mul,
      map_inv,map_inv,isMulCommutative_iff.mp ‹IsMulCommutative Q› (π a)]
    group
  let _ := Fintype.ofFinite Q
  rw [Nat.card_eq_fintype_card]
  exact (RankWeights.independent (D := D) φ g hz
    (fun i j h => distinguish π hk _ _ (by rwa [hg,hg])) hu).fintype_card_le_finrank

include hk hπ hφ in
theorem power_bound [Finite G] {S A : Type} [Group S] [IsSimpleGroup S] [Group.IsPerfect S]
    [Finite A] (e : Q ≃* (A → S)) :
    Nat.card A ≤ Module.finrank D R := by
  classical
  let w := (Subgroup.topEquiv (G := Q)).trans e
  let L := fun i => Classical.choice (RadicalFree.exists_lift π hπ
    (Axis.axis w i) (Axis.injective w i))
  obtain ⟨g,hg⟩ := RankAxes.independent (D := D) φ hφ (fun i => (L i).L)
    (Axis.active w L) (fun i j hij => (L i).commute (L j) hk.le (Axis.commute w hij))
  let _ := Fintype.ofFinite A
  rw [Nat.card_eq_fintype_card]
  exact hg.fintype_card_le_finrank

include hk hπ hφ hu in
theorem narrow [Finite G] [Nontrivial R] {B : Type} [Group B] [Finite B] {M : Subgroup B}
    [M.Normal] (hn : MinimalNormal M) (e : Q ≃* M) {m : ℕ}
    (he : Module.finrank D R = m^2) : Narrow M m := by
  have : Finite Q := Finite.of_injective _ e.injective
  by_cases ha : IsMulCommutative M
  · have : IsMulCommutative Q := isMulCommutative_iff.mpr fun u v =>
      e.injective (by rw [map_mul,map_mul,isMulCommutative_iff.mp ha])
    left
    rw [← he,← Nat.card_congr e.toEquiv]
    exact abelian_bound π hπ hk D φ hu
  obtain ⟨S,_,_,_,_,A,_,_,⟨f⟩⟩ := hn.power ha
  exact .inr ⟨S,_,‹Finite S›,‹IsSimpleGroup S›,‹Group.IsPerfect S›,A,‹Finite A›,
    ‹Nonempty A›,⟨f⟩,(power_bound π hπ hk D φ hφ (e.trans f)).trans_eq he⟩

end RankLayer

end GI.LogSquared.Positions
end

