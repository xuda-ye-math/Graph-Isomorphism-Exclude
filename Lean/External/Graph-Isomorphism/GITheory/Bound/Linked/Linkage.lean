module

public import GITheory.Bound.Linked.Boundary

@[expose] public section

/-!
# Correlated rows inside the top kernel

A part can act simultaneously on several rows. Its silent subgroup
records the vanishing of that action. The source relation on a row
propagates vanishing from either incident part to the other. No
uniqueness of a lift in the permutation cover is needed.
-/

namespace GI.Faithful.Linked

structure Linkage {G Q I X P C : Type*} [Group G] [Group Q]
    {S : System G Q I X} (A : Parts S.rows P) (a : X → C) where
  silent : P → Subgroup G
  split : ∀ p g, S.top g = 1 → ∃ h, S.top h = 1 ∧ g*h⁻¹ ∈ silent p ∧
    ∀ q, q ≠ p → h ∈ silent q
  trivial : ∀ i g, S.top g = 1 → ((∀ p, A.meets p i → g ∈ silent p) ↔
    ∀ x ∈ S.fiber i, S.points.act x g = x)
  propagates : ∀ i g, S.top g = 1 → S.holds a a i g →
    (g ∈ silent (A.left i) ↔ g ∈ silent (A.right i))

namespace Linkage

variable {G Q I X P C : Type*} [Group G] [Group Q] {S : System G Q I X}
    {A : Parts S.rows P} {a : X → C} (L : Linkage (S := S) A a)

theorem propagate (i : I) {p q : P} (hp : A.meets p i) (hq : A.meets q i)
    {g : G} (hg : S.top g = 1) (hh : S.holds a a i g) (hs : g ∈ L.silent p) :
    g ∈ L.silent q := by
  rcases hp with rfl | rfl <;> rcases hq with rfl | rfl
  · exact hs
  · exact (L.propagates i g hg hh).mp hs
  · exact (L.propagates i g hg hh).mpr hs
  exact hs

theorem agree (i : I) {g h : G} (hg : S.top g = 1) (hh : S.top h = 1)
    (hs : ∀ p, A.meets p i → g*h⁻¹ ∈ L.silent p) :
    ∀ x ∈ S.fiber i, S.points.act x g = S.points.act x h := by
  have he : S.top (g*h⁻¹) = 1 := by rw [map_mul,map_inv,hg,hh,inv_one,mul_one]
  intro x hx
  have ht := (L.trivial i _ he).mp hs x hx
  rw [S.points.act_mul] at ht
  simpa only [S.points.inv_act] using congrArg (fun y => S.points.act y h) ht

variable [DecidableEq P]

theorem split_set (s : Finset P) (g : G) (hg : S.top g = 1) :
    ∃ h, S.top h = 1 ∧ (∀ p ∈ s, g*h⁻¹ ∈ L.silent p) ∧
      ∀ p ∉ s, h ∈ L.silent p := by
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨1,map_one _,fun p hp => (Finset.notMem_empty p hp).elim,
      fun p _ => (L.silent p).one_mem⟩
  | @insert p s _ ih =>
    obtain ⟨h,hh,hs,ht⟩ := ih
    obtain ⟨k,hk,he,hf⟩ := L.split p (g*h⁻¹) (by rw [map_mul,map_inv,hg,hh,inv_one,mul_one])
    refine ⟨k*h,by rw [map_mul,hk,hh,one_mul],?_,?_⟩
    · intro q hq
      rw [mul_inv_rev,← mul_assoc]
      by_cases h : q = p
      · exact h ▸ he
      exact (L.silent q).mul_mem (hs q ((Finset.mem_insert.mp hq).resolve_left h))
        ((L.silent q).inv_mem (hf q h))
    intro q hq
    rw [Finset.mem_insert,not_or] at hq
    exact (L.silent q).mul_mem (hf q hq.1) (ht q hq.2)

variable [Fintype I]

theorem silent_ball (i : I) (r : ℕ) {g : G} (hg : S.top g = 1)
    (hr : ∀ x ∈ S.fiber i, S.points.act x g = x)
    (ha : ∀ j ∈ A.ball i r, S.holds a a j g) :
    ∀ p ∈ A.touch (A.ball i r), g ∈ L.silent p := by
  induction r with
  | zero =>
    intro p hp
    obtain ⟨j,hj,hm⟩ := (A.mem_touch _ p).mp hp
    rw [Parts.ball,Finset.mem_singleton] at hj
    exact (L.trivial i g hg).mpr hr p (hj ▸ hm)
  | succ r ih =>
    have ht := ih fun j hj => ha j (A.grows _ hj)
    intro p hp
    obtain ⟨j,hj,hm⟩ := (A.mem_touch _ p).mp hp
    obtain ⟨k,hk,q,hq,hs⟩ := (A.ball_succ _ _ _).mp hj
    exact L.propagate j hq hm hg (ha j hj) (ht q ((A.mem_touch _ q).mpr ⟨k,hk,hs⟩))

end Linkage
end GI.Faithful.Linked
