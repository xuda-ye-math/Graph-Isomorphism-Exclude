module

public import GITheory.Group.Affine.Summands.Local

@[expose] public section

/-!
# Listing the translation subgroup and finding the prime

Enumerate one representative for each image of a single base point.
Regularity turns this list into an enumeration of the subgroup itself.
The least prime factor of the degree is its exponent.
-/

namespace GI.Affine

open scoped IsMulCommutative

variable {G X : Type} [Group G] {M : Subgroup G} [M.Normal] [IsMulCommutative M]

theorem prime_of_degree [Finite G] (hm : MinimalNormal M) {b : ℕ} (hb : Nat.card M = b) :
    b.minFac.Prime ∧ ∀ x : M, x^b.minFac = 1 := by
  have : Nontrivial M := (Subgroup.nontrivial_iff_ne_bot M).mpr hm.nontrivial
  have h : 1 < b := hb ▸ Finite.one_lt_card (α := M)
  have hp := Nat.minFac_prime h.ne'
  have : Fact b.minFac.Prime := ⟨hp⟩
  obtain ⟨x,hx⟩ := exists_prime_orderOf_dvd_card' b.minFac
    (show b.minFac ∣ Nat.card M by rw [hb]; exact Nat.minFac_dvd _)
  obtain ⟨q,hq,he⟩ := hm.prime_exponent
  have hd := orderOf_dvd_of_pow_eq_one (he x)
  rw [hx] at hd
  exact ⟨hp,(hq.dvd_iff_eq hp.ne_one).mp hd ▸ he⟩

variable [Fintype X] [DecidableEq X] (φ : G →* Equiv.Perm X) (a : X)
    (s : List G) (hs : listGroup s = M)

def translations : List M :=
  (Sift.orbitReps (RightAction.ofPerm φ) a s).pmap (fun x h => ⟨x,h⟩) (by
    rw [← hs]
    exact Sift.orbitReps_inside _ _ _)

omit [M.Normal] [IsMulCommutative M] in
theorem length_translations : (translations φ a s hs).length ≤ Fintype.card X := by
  rw [translations,List.length_pmap]
  exact Sift.orbitReps_length _ _ _

variable (hf : Function.Injective φ) (ht : ((RightAction.ofPerm φ).comap M.subtype).Transitive)

include hf ht

omit [M.Normal] in
theorem translations_cover (x : M) : x ∈ translations φ a s hs := by
  let ρ := RightAction.ofPerm φ
  have hρ : Function.Injective ρ.toPerm := by rwa [RightAction.toPerm_ofPerm]
  obtain ⟨g,hg,he⟩ := Sift.orbitReps_complete ρ a s
    (show x.val ∈ listGroup s from hs.symm ▸ x.property)
  have hm : g ∈ M := hs ▸ Sift.orbitReps_inside ρ a s _ hg
  exact List.mem_pmap.mpr ⟨g,hg,Subtype.ext ((RightAction.free_commutative hρ ht a).unique
    hm x.property he)⟩

omit [M.Normal] [Fintype X] [DecidableEq X] in
theorem unique_at (x y : M) (h : φ x.val a = φ y.val a) : x = y := by
  have hρ : Function.Injective (RightAction.ofPerm φ).toPerm := by
    rwa [RightAction.toPerm_ofPerm]
  have he : (RightAction.ofPerm φ).act a x⁻¹.val = (RightAction.ofPerm φ).act a y⁻¹.val := by
    simpa only [RightAction.ofPerm_act,Subgroup.coe_inv,map_inv,inv_inv] using h
  exact inv_injective (Subtype.ext ((RightAction.free_commutative hρ ht a).unique
    x⁻¹.property y⁻¹.property he))

end GI.Affine
