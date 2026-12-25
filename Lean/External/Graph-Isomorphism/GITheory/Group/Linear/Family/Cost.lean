module

public import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
public import GITheory.Group.Linear.Family.Half
public import GITheory.Group.Linear.Family.Split

@[expose] public section

/-!
# Multiplicative cost for commuting perfect linear groups

Suppose a factor with a nontrivial quotient of order at most q^(m²)
in the class GammaHat(q^m) costs at most q^(cm). Every family with each factor
active on an m-dimensional space costs at most q^(2cm). This works
for arbitrary linear representations, including those that are not
completely reducible.
-/

namespace GI.Linear.Family

def Rate (G : Type*) [Group G] (q c b : ℕ) : Prop :=
  ∀ N : Subgroup G, ∀ [N.Normal], N ≠ ⊤ → ∀ m : ℕ, GammaHat (q^m) (G ⧸ N) →
    Nat.card (G ⧸ N) ≤ q^(m^2) →
    b ≤ q^(m*c)

variable {ι : Type*} {G : ι → Type*} [∀ i, Group (G i)]
    {K : Type*} [Field K] [Finite K] {c : ℕ} {b : ι → ℕ}
    (hr : ∀ i, Rate (G i) (Nat.card K) c (b i))

include hr

set_option linter.unusedSectionVars false in
theorem single {V : Type*} [AddCommGroup V] [Module K V] [Finite V]
    {s : Finset ι} {f : ∀ i, G i →* (V ≃ₗ[K] V)}
    (ha : Active s f) {i : ι} (hi : i ∈ s) :
    b i ≤ Nat.card K^(Module.finrank K V * c) := by
  have : Finite (Module.End K V) := Finite.of_injective
    (fun u : Module.End K V => (u : V → V)) (fun _ _ he => LinearMap.ext (congrFun he))
  apply hr i (f i).ker (mt MonoidHom.ker_eq_top_iff.mp (ha i hi))
  · let _ := Fintype.ofFinite V
    let e := QuotientGroup.quotientKerEquivRange (f i)
    let ℓ : (V ≃ₗ[K] V) →* Equiv.Perm V := {
      toFun := LinearEquiv.toEquiv
      map_one' := rfl
      map_mul' _ _ := rfl }
    have hi : Function.Injective ℓ := fun _ _ he => LinearEquiv.ext
      (fun x => DFunLike.congr_fun he x)
    exact GammaHat.of_injective e.toMonoidHom e.injective
      ((GammaHat.of_injective ℓ hi (GammaHat.perm
        (by rw [← Nat.card_eq_fintype_card,Module.natCard_eq_pow_finrank (K := K)]))).subgroup _)
  rw [Nat.card_congr (QuotientGroup.quotientKerEquivRange (f i)).toEquiv]
  apply (Subgroup.card_le_card_group _).trans
  apply (Nat.card_le_card_of_injective _ (LinearEquiv.toLinearMap_injective (R := K)
    (M := V) (M₂ := V) (σ := RingHom.id K))).trans
  rw [Module.natCard_eq_pow_finrank (K := K),Module.finrank_linearMap,pow_two]

variable [∀ i, Group.IsPerfect (G i)]

theorem product (V : Type*) [AddCommGroup V] [Module K V] [Finite V]
    (s : Finset ι) (f : ∀ i, G i →* (V ≃ₗ[K] V)) (ha : Active s f) (hc : Commuting s f) :
    ∏ i ∈ s, b i ≤ Nat.card K^(Module.finrank K V * (2*c)) := by
  classical
  rcases s.eq_empty_or_nonempty with he | ⟨i,hi⟩
  · rw [he,Finset.prod_empty]
    exact Nat.one_le_pow _ _ Nat.card_pos
  by_cases hs : Simple s f
  · obtain ⟨U,hu,ha',hp,hhalf⟩ := hs.half ha hc hi
    have hlt : Module.finrank K U < Module.finrank K V := by omega
    have hu' := product U (s.erase i) hu.restrict ha'
      (hu.restrict_commuting (hc.mono (Finset.erase_subset i s)))
    rw [← Finset.mul_prod_erase _ b hi]
    apply (Nat.mul_le_mul (single hr ha hi) hu').trans
    rw [← pow_add]
    apply Nat.pow_le_pow_right Nat.card_pos
    rw [← mul_assoc,← mul_assoc,← add_mul]
    exact Nat.mul_le_mul_right _ (by omega)
  obtain ⟨U,hu,hb,ht,_⟩ := exists_minimal hs
  obtain ⟨t,u,hts,hus,hd,he,hat,hau⟩ := hu.split ha
  have hdim := U.finrank_quotient_add_finrank
  have hp : Module.finrank K U ≠ 0 := mt Submodule.finrank_eq_zero.mp hb
  have hlt := Submodule.finrank_lt ht
  have hlt' : Module.finrank K (V ⧸ U) < Module.finrank K V := by omega
  have h1 := product U t hu.restrict hat ((hu.restrict_commuting hc).mono hts)
  have : Finite (V ⧸ U) := Finite.of_surjective _ U.mkQ_surjective
  have h2 := product (V ⧸ U) u hu.quotient hau ((hu.quotient_commuting hc).mono hus)
  rw [← he,Finset.prod_union hd]
  apply (Nat.mul_le_mul h1 h2).trans
  rw [← pow_add,← add_mul,add_comm,hdim]
termination_by Module.finrank K V

theorem product_card (V : Type*) [AddCommGroup V] [Module K V] [Finite V]
    (s : Finset ι) (f : ∀ i, G i →* (V ≃ₗ[K] V)) (ha : Active s f) (hc : Commuting s f) :
    ∏ i ∈ s, b i ≤ (Nat.card V)^(2*c) := by
  rw [Module.natCard_eq_pow_finrank (K := K),← pow_mul]
  exact product hr V s f ha hc

end GI.Linear.Family
