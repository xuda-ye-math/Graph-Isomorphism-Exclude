module

public import GITheory.Group.Chevalley.Derived

@[expose] public section

/-!
# Central quotients above the derived subgroup

This form of the matrix bound handles intermediate subgroups of a
finite fixed group. For fields smaller than four elements, a direct
count of all matrices suffices.
-/

namespace GI.Chevalley

universe u v
variable {F : Type v} [Field F] [Finite F] {G E H : Type*} [Group G] [Field E]
  [Group H] {T : Type u} [Group T] {Z W : Type*} [AddCommGroup Z] [Module E Z]
  [AddCommGroup W] [Module E W]
  (ℓ : Z →ₗ[E] E) (ι : F →+* E)
  (j : (Space E Z W ≃ₗ[E] Space E Z W) →* G) (hj : Function.Injective j)
  (f : H →* G) (hf : Function.Injective f)

include hj hf in
omit [Finite F] in
theorem image_power (hx : ∀ a, j (upper ℓ W (ι a)) ∈ f.range)
    (hy : ∀ a, j (lower ℓ W (ι a)) ∈ f.range)
    (p : H →* T) (hk : p.ker ≤ Subgroup.center H) : PowerScalars T F 2 := by
  let e : H ≃* f.range := MulEquiv.ofBijective f.rangeRestrict
    ⟨fun _ _ he => hf (congrArg Subtype.val he),f.rangeRestrict_surjective⟩
  apply power ℓ ι j hj hx hy (p.comp e.symm.toMonoidHom)
  intro a ha
  apply Subgroup.mem_center_iff.mpr
  intro b
  apply e.symm.injective
  rw [map_mul,map_mul]
  exact Subgroup.mem_center_iff.mp (hk (show e.symm a ∈ p.ker from ha)) _

include hj hf in
theorem derived_power (hF : 4 ≤ Nat.card F)
    (hx : ∀ a, j (upper ℓ W (ι a)) ∈ f.range)
    (hy : ∀ a, j (lower ℓ W (ι a)) ∈ f.range)
    {K : Subgroup H} (hK : commutator H ≤ K)
    (p : K →* T) (hk : p.ker ≤ Subgroup.center K) : PowerScalars T F 2 := by
  obtain ⟨ha,hb⟩ := derived ℓ ι j hF hx hy
  have hl : ⁅f.range,f.range⁆ ≤ (f.comp K.subtype).range := by
    rw [MonoidHom.range_comp,K.range_subtype]
    have ht := Subgroup.map_mono (f := f) hK
    rwa [commutator_def,Subgroup.map_commutator,Subgroup.map_top] at ht
  exact image_power ℓ ι j hj (f.comp K.subtype) (hf.comp K.subtype_injective) (fun a => hl (ha a))
    (fun a => hl (hb a)) p hk

variable {V : Type*} [AddCommGroup V] [Module E V] [Finite V] {e n b : ℕ}

theorem derived_bound (j : (Space E Z W ≃ₗ[E] Space E Z W) →* (V ≃ₗ[E] V))
    (hj : Function.Injective j) (f : H →* (V ≃ₗ[E] V)) (hf : Function.Injective f)
    (hx : ∀ a, j (upper ℓ W (ι a)) ∈ f.range)
    (hy : ∀ a, j (lower ℓ W (ι a)) ∈ f.range)
    {K : Subgroup H} (hK : commutator H ≤ K) (p : K →* T)
    (hp : Function.Surjective p) (hk : p.ker ≤ Subgroup.center K)
    (hn : Module.finrank E V ≤ n) (he : Nat.card E ≤ Nat.card F ^ e)
    (hb : e*n^2 ≤ b) (hs : Nat.card F < 4 → 2*(e*n^2) ≤ b) :
    Simple.BoundedRoot.{u,v} T b := by
  have ho := order_of_cover (f.comp K.subtype) (hf.comp K.subtype_injective) p hp hn he
  by_cases hF : 4 ≤ Nat.card F
  · exact (Simple.BoundedRoot.of_field (derived_power ℓ ι j hj f hf hF hx hy hK p hk) ho).mono hb
  · apply Simple.BoundedRoot.of_small
    have hu : Nat.card F ≤ 2^2 := by omega
    refine ho.trans ((Nat.pow_le_pow_left hu _).trans ?_)
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (hs (by omega))

end GI.Chevalley
