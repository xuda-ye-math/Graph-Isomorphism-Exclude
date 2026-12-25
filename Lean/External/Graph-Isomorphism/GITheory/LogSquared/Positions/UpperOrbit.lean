module

public import GITheory.LogSquared.Positions.UpperDetect

@[expose] public section

/-!
# The simple power seen on a single position fits its matrix algebra
-/

noncomputable section
namespace GI.LogSquared.Positions
open GI.Vector.Source Function Subgroup

namespace Upper
open RadicalFree Module GI.Abelian.Heavy
variable {I G Q : Type} [Group G] [Group Q] [Fintype I] (A : Named G I)
    [∀ i, Finite (A.E i)] [Finite G] [Finite Q] {q : G →* Q}
    [Group.IsSolvable q.ker] (hq : Surjective q) (hr : RadicalFree Q)
    {k : ℕ} (hk : 0 < k) (hg : A.Gap q k)

omit [Fintype I] [Finite G] [Finite Q] [Group.IsSolvable q.ker] [∀ i, Finite (A.E i)] in
theorem section_of_inf {B : Type} [Group B] (f : G →* B)
    (M : Subgroup Q) (h : M ⊓ f.ker.map q = ⊥) (ho : Surjective q) : IsSection B M := by
  let u := f.comp (M.comap q).subtype
  have hl : u.ker ≤ (q.subgroupComap M).ker := by
    intro x hx
    apply MonoidHom.mem_ker.mpr
    apply Subtype.ext
    have hx' : q x.val ∈ M ⊓ f.ker.map q := ⟨x.property,mem_map_of_mem q (show x.val ∈ f.ker from hx)⟩
    rwa [h,mem_bot] at hx'
  obtain ⟨v,hv,_⟩ := Simple.descend_range u _ (q.subgroupComap_surjective M ho) hl
  exact ⟨u.range,v,hv⟩

omit [Fintype I] [Finite G] in
theorem dim_le (i : I) : finrank (A.E i) (A.V i) ≤ A.width i :=
  Nat.le_mul_of_pos_right _ (Nat.clog_pos (by decide) Finite.one_lt_card)

omit [Fintype I] [Finite G] in
theorem matrix_card (i : I) :
    Nat.card (A.V i ≃ₗ[A.E i] A.V i) ≤ 2^(A.width i ^ 2) := by
  let F := A.E i
  let V := A.V i
  have : Finite V := Module.finite_of_finite F
  have : Finite (Module.End F V) := Finite.of_injective
    (fun f : Module.End F V => (f : V → V)) (fun _ _ he => LinearMap.ext (congrFun he))
  have h := Nat.card_le_card_of_injective _ (LinearEquiv.toLinearMap_injective (R := F)
    (M := V) (M₂ := V) (σ := RingHom.id F))
  rw [Module.natCard_eq_pow_finrank (K := F) (V := Module.End F V),
    Module.finrank_linearMap,pow_mul,← Module.natCard_eq_pow_finrank] at h
  rw [pow_two,pow_mul]
  exact h.trans ((Nat.pow_le_pow_right Nat.card_pos (dim_le A i)).trans
    (Nat.pow_le_pow_left (A.vector_size i) _))

include hq hr hk hg
theorem orbit {r : ℕ} (hw : ∀ i, A.width i ≤ r)
    (M : minima Q) : Nat.card M.val ≤ 2^(r^2) := by
  obtain ⟨i,hi⟩ := detects A hq hr hk hg M
  have : Finite (A.V i) := Module.finite_of_finite (A.E i)
  have : Finite (A.V i ≃ₗ[A.E i] A.V i) := Finite.of_injective
    (fun g : A.V i ≃ₗ[A.E i] A.V i => (g : A.V i → A.V i)) (fun _ _ he => LinearEquiv.ext (congrFun he))
  obtain ⟨L,f,hf⟩ := section_of_inf _ _ hi hq
  exact (Nat.card_le_card_of_surjective f hf).trans (L.card_le_card_group.trans
    ((matrix_card A i).trans (Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_left (hw i) 2))))

theorem degree {r : ℕ} (hw : ∀ i, A.width i ≤ r)
    (M : minima Q) (D : Power M) : Nat.card D.index ≤ r^2 := by
  have h := orbit A hq hr hk hg hw M
  rw [Nat.card_congr D.equivalence.toEquiv,Nat.card_fun] at h
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    ((Nat.pow_le_pow_left (show 2 ≤ Nat.card D.T from Finite.one_lt_card) _).trans h)

end Upper

end GI.LogSquared.Positions
end

