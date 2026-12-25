module

public import GITheory.Group.Simple.Neighbor

@[expose] public section

/-!
# Point tests with a general budget

The primitive reductions use two numerical properties of a test
budget. Restricting to fewer letters cannot increase it. Restricting
to at most half as many letters pays for one extra fixed point.
-/

namespace GI.RightAction

universe u v w

variable {G H T X Y : Type*} [Group G] [Group H] [Group T]

def TestWithin (ρ : RightAction G X) (p : G →* T) (m : ℕ) : Prop :=
  ∃ s : Finset X, s.Nonempty ∧ s.card ≤ m ∧
    ∃ t, ∀ g, (∀ x ∈ s, ρ.act x g = x) → p g ≠ t

namespace TestWithin

variable {ρ : RightAction G X} {σ : RightAction H Y} {p : G →* T} {q : H →* T} {m n : ℕ}

theorem mono (h : ρ.TestWithin p m) (hle : m ≤ n) : ρ.TestWithin p n := by
  obtain ⟨s,hs,hl,ht⟩ := h
  exact ⟨s,hs,hl.trans hle,ht⟩

theorem singleton (x : X) (t : T) (h : ∀ g ∈ ρ.stabilizer x, p g ≠ t) :
    ρ.TestWithin p 1 :=
  ⟨{x}, Finset.singleton_nonempty _,le_rfl,t,
    fun g hg => h g (hg x (Finset.mem_singleton_self _))⟩

theorem lift (f : G →* H) (u : Y → X) (hp : ∀ g, q (f g) = p g)
    (hu : ∀ g y, ρ.act (u y) g = u y → σ.act y (f g) = y)
    (h : σ.TestWithin q m) : ρ.TestWithin p m := by
  classical
  obtain ⟨s,hs,hl,t,ht⟩ := h
  refine ⟨s.image u,hs.image u,Finset.card_image_le.trans hl,t,?_⟩
  intro g hg
  rw [← hp]
  exact ht (f g) (fun y hy => hu g y (hg _ (Finset.mem_image_of_mem u hy)))

theorem block (K : Subgroup G) (τ : RightAction K Y) (u : Y → X)
    (hk : ∀ g y, ρ.act (u y) g = u y → g ∈ K)
    (hu : ∀ (g : K) y, ρ.act (u y) g.val = u y → τ.act y g = y)
    (h : τ.TestWithin (p.comp K.subtype) m) : ρ.TestWithin p m := by
  classical
  obtain ⟨s,hs,hl,t,ht⟩ := h
  refine ⟨s.image u,hs.image u,Finset.card_image_le.trans hl,t,?_⟩
  intro g hg
  obtain ⟨y,hy⟩ := hs
  have hmem := hk g y (hg _ (Finset.mem_image_of_mem u hy))
  exact ht ⟨g,hmem⟩ (fun z hz => hu _ z (hg _ (Finset.mem_image_of_mem u hz)))

theorem of_range (ρ : RightAction G X) (p : G →* T) (hp : Function.Surjective p)
    (hker : ρ.toPerm.ker ≤ p.ker)
    (h : ∀ q : ρ.toPerm.range →* T, Function.Surjective q →
      (ofPerm ρ.toPerm.range.subtype).TestWithin q m) : ρ.TestWithin p m := by
  obtain ⟨q,hq,he⟩ := Simple.descend_range ρ.toPerm p hp hker
  refine lift ρ.toPerm.rangeRestrict id he ?_ (h q hq)
  intro g y hy
  change (ρ.toPerm g)⁻¹ y = y
  rwa [ρ.inv_toPerm_apply]

theorem add_point (ρ : RightAction G X) (x : X) (τ : RightAction (ρ.stabilizer x) Y)
    (p : G →* T) (i : Y → X)
    (hi : ∀ g : ρ.stabilizer x, ∀ y, ρ.act (i y) g.val = i y → τ.act y g = y)
    (h : τ.TestWithin (p.comp (ρ.stabilizer x).subtype) m) : ρ.TestWithin p (m+1) := by
  classical
  obtain ⟨s,_,hl,t,ht⟩ := h
  refine ⟨insert x (s.image i),Finset.insert_nonempty _ _,
    (Finset.card_insert_le _ _).trans (Nat.succ_le_succ (Finset.card_image_le.trans hl)),t,?_⟩
  intro g hg
  exact ht ⟨g,hg _ (Finset.mem_insert_self _ _)⟩ (fun a ha => hi _ a
    (hg _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ ha))))

end TestWithin

structure TestBudget (f : ℕ → ℕ) : Prop where
  mono : Monotone f
  one : 1 ≤ f 1
  double : ∀ n, 0 < n → f n + 1 ≤ f (2*n)

namespace TestBudget

open GI.Primitive

variable {f : ℕ → ℕ} (hf : TestBudget f)
include hf

theorem positive [Finite X] (x : X) : 1 ≤ f (Nat.card X) := by
  have : Nonempty X := ⟨x⟩
  exact hf.one.trans (hf.mono Nat.card_pos)

theorem add_point [Finite Y] (ρ : RightAction G X) (x : X) (σ : RightAction (ρ.stabilizer x) Y)
    (p : G →* T) (i : Y → X) (hn : 2 * Nat.card Y ≤ Nat.card X)
    (hi : ∀ g : ρ.stabilizer x, ∀ y, ρ.act (i y) g.val = i y → σ.act y g = y)
    (h : σ.TestWithin (p.comp (ρ.stabilizer x).subtype) (f (Nat.card Y))) :
    ρ.TestWithin p (f (Nat.card X)) := by
  have : Nonempty Y := by obtain ⟨s,⟨y,_⟩,_⟩ := h; exact ⟨y⟩
  exact (TestWithin.add_point ρ x σ p i hi h).mono
    ((hf.double _ Nat.card_pos).trans (hf.mono hn))

omit hf in
theorem logarithmic : TestBudget (fun n => 1 + Nat.log 2 n) where
  mono := fun _ _ h => Nat.add_le_add_left (Nat.log_mono_right h) _
  one := Nat.le_add_right _ _
  double n hn := by
    have hlog : Nat.log 2 n + 1 ≤ Nat.log 2 (2*n) := by
      apply Nat.le_log_of_pow_le (by decide)
      rw [pow_succ']
      exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ hn.ne')
    omega

end TestBudget

end GI.RightAction
