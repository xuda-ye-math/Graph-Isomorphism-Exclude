module

public import GITheory.Group.Chevalley.Torus

@[expose] public section

/-!
# A pair of long-root matrices in a linear cover

The coefficient field may be an extension of the root field. This
allows fixed points under a diagram and field automorphism to use
the same matrix argument. No lower bound on either field is needed.
-/

namespace GI.Chevalley

universe u v w
variable {F : Type v} [Field F] {E : Type w} [Field E]
  {Z W G : Type*} [AddCommGroup Z] [Module E Z] [AddCommGroup W] [Module E W] [Group G]
  {T : Type u} [Group T]

theorem Root.quotient_of_opposed (r : Root F G) (y : G)
    (hy : ∀ a, a ≠ 0 → ¬ Commute (r.x a) y) (p : G →* T)
    (hk : p.ker ≤ Subgroup.center G) : PowerScalars T F 2 := by
  refine ⟨fun a => p (r.x a),?_,fun a b => ?_,fun b => ⟨p (r.h b),fun a => ?_⟩⟩
  · intro a b hab
    by_contra hn
    have hm : r.x (a-b) ∈ p.ker := by
      change p (r.x (a-b)) = 1
      rw [r.sub,map_mul,map_inv,show p (r.x a) = p (r.x b) from hab,mul_inv_cancel]
    exact hy _ (sub_ne_zero.mpr hn) (Subgroup.mem_center_iff.mp (hk hm) y).symm
  · simp only [r.add,map_mul]
  · rw [← map_mul,← map_mul,r.scale]

variable (ℓ : Z →ₗ[E] E) (ι : F →+* E)
  (j : (Space E Z W ≃ₗ[E] Space E Z W) →* G) (hj : Function.Injective j)
  {K : Subgroup G}

theorem torus_mem (hx : ∀ a, j (upper ℓ W (ι a)) ∈ K)
    (hy : ∀ a, j (lower ℓ W (ι a)) ∈ K) (c : Fˣ) :
    j (torus ℓ W (Units.map ι.toMonoidHom c)) ∈ K := by
  have hw (u : Fˣ) : j (weyl ℓ W (Units.map ι.toMonoidHom u)) ∈ K := by
    have he : -(ι (u:F))⁻¹ = ι (-(u:F)⁻¹) := by rw [map_neg,map_inv₀]
    rw [weyl,map_mul,map_mul]
    apply K.mul_mem (K.mul_mem (hx _) _) (hx _)
    change j (lower ℓ W (-(ι (u:F))⁻¹)) ∈ K
    rw [he]
    exact hy _
  rw [torus,map_mul]
  refine K.mul_mem (hw c) ?_
  have he : Units.map ι.toMonoidHom (-1) = -1 := by
    apply Units.ext
    change ι (↑(-1 : Fˣ)) = _
    simp
  exact he ▸ hw (-1)

include hj in
theorem power (hx : ∀ a, j (upper ℓ W (ι a)) ∈ K)
    (hy : ∀ a, j (lower ℓ W (ι a)) ∈ K)
    (p : K →* T) (hk : p.ker ≤ Subgroup.center K) : PowerScalars T F 2 := by
  let r := (((root ℓ W).restrict ι).map j hj).subgroup (K := K)
    hx (torus_mem ℓ ι j hx hy)
  apply r.quotient_of_opposed ⟨_,hy 1⟩ _ p hk
  intro a ha he
  have he' := congrArg Subtype.val he.eq
  change j (upper ℓ W (ι a)) * j (lower ℓ W (ι 1)) =
    j (lower ℓ W (ι 1)) * j (upper ℓ W (ι a)) at he'
  rw [← map_mul,← map_mul,map_one] at he'
  exact opposed ℓ W (ι a) ((map_ne_zero ι).mpr ha) (hj he')

variable {V : Type*} [AddCommGroup V] [Module E V] [Finite V]
  [Finite F] {n b : ℕ}

theorem order_of_cover (f : G →* (V ≃ₗ[E] V)) (hf : Function.Injective f)
    (p : G →* T)
    (hp : Function.Surjective p) (hn : Module.finrank E V ≤ n)
    (hb : Nat.card E ≤ Nat.card F ^ b) :
    Nat.card T ≤ Nat.card F ^ (b*n^2) := by
  let _ : Finite G := Finite.of_injective (fun g : G => (f g).toFun)
    (fun _ _ he => hf (LinearEquiv.ext (congrFun he)))
  let _ := Module.Finite.of_finite (R := E) (M := V)
  have ho := Simple.linear_order (fun g : G => (f g).toLinearMap)
    (LinearEquiv.toLinearMap_injective.comp hf) p hp
  rw [Module.natCard_eq_pow_finrank (K := E) (V := V),← pow_mul] at ho
  rw [pow_mul,pow_two]
  exact ho.trans ((Nat.pow_le_pow_left hb _).trans
    (Nat.pow_le_pow_right (Nat.pow_pos Nat.card_pos) (Nat.mul_le_mul hn hn)))

theorem order {H : Subgroup (V ≃ₗ[E] V)} (p : H →* T)
    (hp : Function.Surjective p) (hn : Module.finrank E V ≤ n)
    (hb : Nat.card E ≤ Nat.card F ^ b) :
    Nat.card T ≤ Nat.card F ^ (b*n^2) := by
  exact order_of_cover H.subtype H.subtype_injective p hp hn hb

theorem bounded (u : (Space E Z W ≃ₗ[E] Space E Z W) →* (V ≃ₗ[E] V))
    (hu : Function.Injective u) {H : Subgroup (V ≃ₗ[E] V)}
    (hx : ∀ a, u (upper ℓ W (ι a)) ∈ H) (hy : ∀ a, u (lower ℓ W (ι a)) ∈ H)
    (p : H →* T) (hp : Function.Surjective p) (hk : p.ker ≤ Subgroup.center H)
    (hn : Module.finrank E V ≤ n) (hb : Nat.card E ≤ Nat.card F ^ b) :
    Simple.BoundedRoot.{u,v} T (b*n^2) :=
  .of_field (power ℓ ι u hu hx hy p hk) (order p hp hn hb)

end GI.Chevalley
