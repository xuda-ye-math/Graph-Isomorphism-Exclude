module

public import GITheory.Group.Simple.Outer
public import Mathlib.GroupTheory.Sylow

@[expose] public section

/-!
# Counting automorphic images after fixing a Sylow subgroup

The product of inner automorphisms with the stabilizer of a subgroup
preserves its conjugacy class. Sylow conjugacy supplies a representative
fixing the chosen Sylow in every left coset of this product. Distinct
cosets must then give distinct images of the subgroup.
-/

namespace GI.Height.OuterBudget.Quad.Sylows

open scoped Pointwise
open MulAction

variable {T : Type*} [Group T] {p : ℕ} [Fact p.Prime]

private theorem representative [Finite T] (S : Sylow p T)
    (U : Subgroup (MulAut T)) (hi : Simple.inner T ≤ U) (x : MulAut T ⧸ U) :
    ∃ a : MulAut T, a • S = S ∧ QuotientGroup.mk a = x := by
  obtain ⟨a,rfl⟩ := QuotientGroup.mk_surjective x
  obtain ⟨t,ht⟩ := exists_smul_eq T S (a⁻¹ • S)
  refine ⟨a * MulAut.conj t,?_,?_⟩
  · rw [mul_smul,← Sylow.smul_def,ht,smul_inv_smul]
  · symm
    apply QuotientGroup.eq.mpr
    rw [inv_mul_cancel_left]
    exact hi ⟨t,rfl⟩

/-- A bound on the number of images under the Sylow stabilizer bounds
the index of the stabilizer of the conjugacy class. -/
theorem index_bound [Finite T] (S : Sylow p T) (D : Subgroup T) (d : ℕ)
    (h : ∀ f : Fin (d+1) → MulAut T,
      (∀ i, S.toSubgroup.map (f i).toMonoidHom = S.toSubgroup) →
        ¬ Function.Injective (fun i => D.map (f i).toMonoidHom)) :
    ∃ U : Subgroup (MulAut T), U.index ≤ d ∧
      ∀ a ∈ U, ∃ t : T, D.map a.toMonoidHom = D.map (MulAut.conj t).toMonoidHom := by
  let U := Simple.inner T ⊔ stabilizer (MulAut T) D
  have hi : Simple.inner T ≤ U := le_sup_left
  have hs : stabilizer (MulAut T) D ≤ U := le_sup_right
  refine ⟨U,?_,?_⟩
  · by_contra! hlt
    let _ := Fintype.ofFinite (MulAut T ⧸ U)
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
      (α := Fin (d+1)) (β := MulAut T ⧸ U) (by
        simpa [U.index_eq_card,Nat.card_eq_fintype_card] using Nat.succ_le_of_lt hlt)
    choose f hf he using fun i => representative S U hi (e i)
    apply h f (fun i => congrArg Sylow.toSubgroup (hf i))
    intro i j hij
    apply e.injective
    rw [← he i,← he j]
    apply QuotientGroup.eq.mpr
    apply hs
    rw [mem_stabilizer_iff,mul_smul,inv_smul_eq_iff]
    exact hij.symm
  · intro a ha
    obtain ⟨_,⟨t,rfl⟩,b,hb,rfl⟩ := Subgroup.mem_sup_of_normal_left.mp ha
    refine ⟨t,?_⟩
    change (MulAut.conj t * b) • D = MulAut.conj t • D
    rw [mul_smul,mem_stabilizer_iff.mp hb]

theorem index_three [Finite T] (S : Sylow p T) (D : Subgroup T)
    (h : ∀ f : Fin 4 → MulAut T,
      (∀ i, S.toSubgroup.map (f i).toMonoidHom = S.toSubgroup) →
        ¬ Function.Injective (fun i => D.map (f i).toMonoidHom)) :
    ∃ U : Subgroup (MulAut T), U.index ≤ 3 ∧
      ∀ a ∈ U, ∃ t : T, D.map a.toMonoidHom = D.map (MulAut.conj t).toMonoidHom :=
  index_bound S D 3 h

/-- Apply the count to a Sylow subgroup given on a covering group. -/
theorem index_three_map {G : Type*} [Group G] [Finite G] (q : G →* T)
    (hq : Function.Surjective q) (S : Sylow p G) (D : Subgroup T)
    (h : ∀ f : Fin 4 → MulAut T,
      (∀ i, (S.toSubgroup.map q).map (f i).toMonoidHom = S.toSubgroup.map q) →
        ¬ Function.Injective (fun i => D.map (f i).toMonoidHom)) :
    ∃ U : Subgroup (MulAut T), U.index ≤ 3 ∧
      ∀ a ∈ U, ∃ t : T, D.map a.toMonoidHom = D.map (MulAut.conj t).toMonoidHom := by
  let _ : Finite T := Finite.of_surjective q hq
  exact index_three (S.mapSurjective hq) D h

end GI.Height.OuterBudget.Quad.Sylows
