module

public import GITheory.LogSquared.Classical.Average

@[expose] public section

/-!
# A nonzero vector with a prescribed moving direction

Retain all previous fixed directions while adding one for every v.
The full line sum in direction g remains zero throughout. The argument
is internal to the given coefficient field.
-/

namespace GI.LogSquared.Classical
open Multiplicative

variable {p : ℕ} [Fact p.Prime] {U V K : Type*}
    [AddCommGroup U] [Module (ZMod p) U] [Field K] [AddCommGroup V] [Module K V]
    (ρ : Multiplicative U →* (V ≃ₗ[K] V))

theorem swap (g v : U) (x : V) : avg ρ p g (avg ρ p v x) = avg ρ p v (avg ρ p g x) := by
  unfold avg
  simp only [act,map_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  change act ρ (j • g) (act ρ (i • v) x) = act ρ (i • v) (act ρ (j • g) x)
  rw [← add,← add,add_comm]

theorem difference (g : U) (x : V) : avg ρ p g (act ρ g x - x) = 0 := by
  have h := (commute ρ (p := p) g g x).symm.trans (fixed ρ g x)
  unfold avg act at *
  simp only [map_sub,Finset.sum_sub_distrib,h,sub_self]

theorem choose_line (hp : (p : K) ≠ 0) (g v : U) {x : V}
    (hx : x ≠ 0) (hg : avg ρ p g x = 0) :
    ∃ i : ZMod p, avg ρ p (v+i • g) x ≠ 0 := by
  by_contra! h
  have he := pencil ρ g v x hg
  simp only [h,Finset.sum_const_zero,← Nat.cast_smul_eq_nsmul K] at he
  exact (smul_ne_zero hp hx) he.symm

theorem refine_list (hp : (p : K) ≠ 0) (g : U) {x : V}
    (hx : x ≠ 0) (hg : avg ρ p g x = 0) (l : List U) :
    ∃ y : V, y ≠ 0 ∧ avg ρ p g y = 0 ∧ ∀ v ∈ l, ∃ i : ZMod p, act ρ (v+i • g) y = y := by
  induction l with
  | nil => exact ⟨x,hx,hg,by simp⟩
  | cons v l ih =>
    obtain ⟨y,hy,hs,hu⟩ := ih
    obtain ⟨i,hi⟩ := choose_line ρ hp g v hy hs
    let w := v+i • g
    refine ⟨avg ρ p w y,hi,?_,?_⟩
    · rw [swap,hs]
      simp [avg,act]
    · intro u h
      rcases List.mem_cons.mp h with rfl|h
      · exact ⟨i,fixed ρ w y⟩
      · obtain ⟨j,hj⟩ := hu u h
        exact ⟨j,by rw [commute,hj]⟩

theorem direction [Fintype U] (hp : (p : K) ≠ 0) {g : U} {x : V} (h : act ρ g x ≠ x) :
    ∃ y : V, y ≠ 0 ∧ avg ρ p g y = 0 ∧ ∀ v, ∃ i : ZMod p, act ρ (v+i • g) y = y := by
  obtain ⟨y,hy,hs,hu⟩ := refine_list ρ hp g (sub_ne_zero.mpr h) (difference ρ g x)
    (Finset.univ : Finset U).toList
  exact ⟨y,hy,hs,fun v => hu v (by simp)⟩

end GI.LogSquared.Classical
