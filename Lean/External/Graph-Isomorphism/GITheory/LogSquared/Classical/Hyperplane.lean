module

public import GITheory.LogSquared.Classical.Direction

@[expose] public section

/-!
# A rational hyperplane and a simultaneous nonzero vector

The coefficient of g modulo the vector stabilizer is well defined
because the line average along g vanishes.
-/

namespace GI.LogSquared.Classical
open Multiplicative

variable {p : ℕ} [Fact p.Prime] {U V K : Type*}
    [AddCommGroup U] [Module (ZMod p) U] [Field K] [AddCommGroup V] [Module K V]
    (ρ : Multiplicative U →* (V ≃ₗ[K] V))

def stabilizer (x : V) : AddSubgroup U where
  carrier := {v | act ρ v x = x}
  zero_mem' := zero ρ _
  add_mem' := by
    intro a b ha hb
    exact (add ρ a b x).trans ((congrArg (act ρ a) hb).trans ha)
  neg_mem' := by
    intro a ha
    have ht : act ρ (-a) (act ρ a x) = x := by rw [← add,neg_add_cancel,zero]
    exact (congrArg (act ρ (-a)) (show act ρ a x = x from ha).symm).trans ht

theorem transverse (hp : (p : K) ≠ 0) {g : U} {y : V}
    (hy : y ≠ 0) (hs : avg ρ p g y = 0) {i : ZMod p}
    (hi : i • g ∈ stabilizer ρ y) : i = 0 := by
  by_contra hn
  have hg := ZMod.smul_mem hi i⁻¹
  rw [inv_smul_smul₀ hn] at hg
  have h (j : ZMod p) : act ρ (j • g) y = y := ZMod.smul_mem hg j
  rw [avg] at hs
  simp only [h,Finset.sum_const,Finset.card_univ,ZMod.card,← Nat.cast_smul_eq_nsmul K] at hs
  exact smul_ne_zero hp hy hs

theorem hyperplane [Fintype U] (hp : (p : K) ≠ 0) {g : U} {x : V} (hx : act ρ g x ≠ x) :
    ∃ (f : U →ₗ[ZMod p] ZMod p) (y : V), f g = 1 ∧ y ≠ 0 ∧ avg ρ p g y = 0 ∧
      ∀ v : U, act ρ v y = y ↔ f v = 0 := by
  obtain ⟨y,hy,hs,hu⟩ := direction ρ hp hx
  let S := stabilizer ρ y
  have solve (v : U) : ∃ i : ZMod p, v-i • g ∈ S := by
    obtain ⟨j,hj⟩ := hu v
    exact ⟨-j,by rw [neg_smul,sub_neg_eq_add]; exact hj⟩
  choose f hf using solve
  have unique (v : U) (i : ZMod p) (h : v-i • g ∈ S) : f v = i := by
    apply sub_eq_zero.mp
    apply transverse ρ hp hy hs
    rw [sub_smul]
    simpa only [sub_sub_sub_cancel_left] using S.sub_mem h (hf v)
  let F : U →+ ZMod p :=
    { toFun := f
      map_zero' := unique 0 0 (by simp)
      map_add' := fun u v => unique (u+v) (f u+f v) (by
        rw [add_smul,add_sub_add_comm]
        exact S.add_mem (hf u) (hf v)) }
  refine ⟨F.toZModLinearMap p,y,unique g 1 (by simp),hy,hs,fun v => ?_⟩
  change v ∈ S ↔ f v = 0
  exact ⟨fun hv => unique v 0 (by simpa),fun hv => by simpa [hv] using hf v⟩

end GI.LogSquared.Classical
