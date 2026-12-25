module

public import GITheory.Group.Classical.Cover

@[expose] public section

/-!
# The paired block lies in the derived isometry group

The elementary commutator in three indices works over every field.
For smaller index sets use the diagonal action of a nonidentity
square scalar.
-/

namespace GI.LinearRoot

open Matrix
open scoped commutatorElement
variable {F ι : Type*} [Field F] [Finite F] [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
private theorem third (h : 3 ≤ Nat.card ι) {i j : ι} (hij : i ≠ j) :
    ∃ k : ι, i ≠ k ∧ k ≠ j := by
  have hsub : ¬ (Set.univ : Set ι) ⊆ {i,j} := by
    intro hs
    have hn := Set.ncard_le_ncard hs
    rw [Set.ncard_univ,Set.ncard_pair hij] at hn
    omega
  obtain ⟨k,_,hk⟩ := Set.not_subset.mp hsub
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff,not_or] at hk
  exact ⟨k,Ne.symm hk.1,hk.2⟩

private theorem fourth (h : 4 ≤ Nat.card F) : ∃ c : Fˣ, (c : F)^2 ≠ 1 := by
  have hsub : ¬ (Set.univ : Set F) ⊆ {0,1,-1} := by
    intro hs
    have hn := (Set.ncard_le_ncard hs).trans (Set.ncard_insert_le _ _)
    have hh := Set.ncard_insert_le (1 : F) {-1}
    rw [Set.ncard_univ] at hn
    rw [Set.ncard_singleton] at hh
    omega
  obtain ⟨c,_,hc⟩ := Set.not_subset.mp hsub
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff,not_or] at hc
  exact ⟨Units.mk0 c hc.1,fun he => (sq_eq_one_iff.mp he).elim hc.2.1 hc.2.2⟩

local notation "u" => SpecialLinearGroup.transvection

theorem root_commutator (h : 3 ≤ Nat.card ι ∨ 4 ≤ Nat.card F)
    {i j : ι} (hij : i ≠ j) (a : F) :
    ∃ x y : SpecialLinearGroup ι F, x * y = u hij a * (y * x) := by
  rcases h with h|h
  · obtain ⟨k,hik,hkj⟩ := third h hij
    exact ⟨u hik a,u hkj 1,by simpa using elementary_relation hik hkj hij a (1 : F)⟩
  obtain ⟨c,hc⟩ := fourth h
  let b := a / ((c : F)^2 - 1)
  have hb : (c : F)^2 * b = a + b := by
    have he := mul_div_cancel₀ a (sub_ne_zero.mpr hc)
    change ((c : F)^2 - 1) * b = a at he
    rwa [sub_mul,one_mul,sub_eq_iff_eq_add] at he
  obtain ⟨x,hx⟩ := torus hij c
  exact ⟨x,u hij b,by rw [hx,hb,add,mul_assoc]⟩

theorem perfect [Nontrivial ι] (h : 3 ≤ Nat.card ι ∨ 4 ≤ Nat.card F) :
    Group.IsPerfect (SpecialLinearGroup ι F) := by
  constructor
  apply top_unique
  intro g _
  apply generate _ _ g
  intro i j hij a
  obtain ⟨x,y,he⟩ := root_commutator h hij a
  have hc : ⁅x,y⁆ = u hij a := by
    rw [commutatorElement_def,he,mul_assoc,← _root_.mul_inv_rev,mul_inv_cancel_right]
  rw [← hc]
  exact Subgroup.commutator_mem_commutator (Subgroup.mem_top x) (Subgroup.mem_top y)

end GI.LinearRoot

namespace GI.ClassicalGroup

variable {F Z : Type*} [Field F] [Finite F] [AddCommGroup Z] [Module F Z]
  {k : ℕ} [NeZero k] {σ : F ≃+* F}

theorem Contains.derived {G : Subgroup (Space (Pair k) F Z ≃ₗ[F] Space (Pair k) F Z)}
    (h : Contains σ G) (hc : 2 ≤ k ∨ 4 ≤ Nat.card F) : Contains σ ⁅G,G⁆ := by
  have hi : 3 ≤ Nat.card (Pair k) ∨ 4 ≤ Nat.card F := by
    rw [Nat.card_sum,Nat.card_fin]
    omega
  have hp := LinearRoot.perfect hi
  let f := block (ι := Pair k) σ Z
  have hr : f.range ≤ G := by
    rintro _ ⟨g,rfl⟩
    exact h g
  have he : ⁅f.range,f.range⁆ = f.range := by
    rw [← Subgroup.map_top,← Subgroup.map_commutator]
    exact congrArg (fun H => H.map f) hp.commutator_eq_top
  intro g
  apply Subgroup.commutator_mono hr hr
  rw [he]
  exact ⟨g,rfl⟩

end GI.ClassicalGroup
