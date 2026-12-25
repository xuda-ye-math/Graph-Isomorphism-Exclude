module

public import GITheory.Group.Semisimple.ClassBound

@[expose] public section

/-!
# Small conjugacy classes from low rank

An element differing from the identity by a sum of `r` rank-one
linear maps has at most `|V|^(2r)` conjugates in any faithful linear
action. The same count remains valid in every quotient.
-/

namespace GI.Simple

variable {G T V F : Type*} [Group G] [Group T] [AddCommGroup V]
  [Field F] [Module F V] {r : ℕ} {x : G}

def LowRank (ρ : G →* (V ≃ₗ[F] V)) (x : G) (r : ℕ) : Prop :=
  ∃ (v : Fin r → V) (ℓ : Fin r → Module.Dual F V),
    ∀ y, ρ x y = y + ∑ i, ℓ i y • v i

variable {ρ : G →* (V ≃ₗ[F] V)}

theorem LowRank.one (v : V) (ℓ : Module.Dual F V)
    (h : ∀ y, ρ x y = y + ℓ y • v) : LowRank ρ x 1 :=
  ⟨fun _ => v,fun _ => ℓ,fun y => by simp [h]⟩

theorem LowRank.two (v w : V) (ℓ m : Module.Dual F V)
    (h : ∀ y, ρ x y = y + (ℓ y • v + m y • w)) : LowRank ρ x 2 :=
  ⟨![v,w],![ℓ,m],fun y => by simp [h,Fin.sum_univ_two]⟩

theorem LowRank.conjugate (h : LowRank ρ x r) (g : G) :
    LowRank ρ (g*x*g⁻¹) r := by
  obtain ⟨v,ℓ,h⟩ := h
  refine ⟨fun i => ρ g (v i),fun i => (ℓ i).comp (ρ g⁻¹).toLinearMap,fun y => ?_⟩
  rw [map_mul,map_mul,mul_apply_eq_comp,mul_apply_eq_comp,h,map_add,map_sum]
  simp

theorem LowRank.bound [Finite V] (h : LowRank ρ x r) (hi : Function.Injective ρ) :
    (conjugatesOf x).ncard ≤ Nat.card V ^ (2*r) := by
  have he (y : conjugatesOf x) : LowRank ρ y.val r := by
    obtain ⟨g,hg⟩ := isConj_iff.mp y.property
    rw [← hg]
    exact h.conjugate g
  unfold LowRank at he
  choose v ℓ hv using he
  let code (y : conjugatesOf x) := (v y,ℓ y)
  have hc : Function.Injective code := by
    intro y z heq
    have he₁ : v y = v z := congrArg Prod.fst heq
    have he₂ : ℓ y = ℓ z := congrArg Prod.snd heq
    apply Subtype.ext
    apply hi
    apply LinearEquiv.ext
    intro w
    rw [hv,hv,he₁,he₂]
  let _ := Module.Finite.of_finite (R := F) (M := V)
  let e := (Module.finBasis F V).toDualEquiv
  let _ : Finite (Module.Dual F V) := Finite.of_surjective e e.surjective
  have hh := Nat.card_le_card_of_injective code hc
  rw [Nat.card_coe_set_eq,Nat.card_prod,Nat.card_fun,Nat.card_fun,Nat.card_fin,
    ← Nat.card_congr e.toEquiv,← pow_add,← two_mul] at hh
  exact hh

theorem class_image [Finite G] (p : G →* T) (hp : Function.Surjective p) (x : G) :
    (conjugatesOf (p x)).ncard ≤ (conjugatesOf x).ncard := by
  let _ : Finite T := Finite.of_surjective p hp
  apply le_trans _ (Set.ncard_image_le (s := conjugatesOf x) (f := p))
  apply Set.ncard_le_ncard
  intro y hy
  obtain ⟨t,rfl⟩ := isConj_iff.mp hy
  obtain ⟨g,rfl⟩ := hp t
  exact ⟨g*x*g⁻¹,isConj_iff.mpr ⟨g,rfl⟩,by simp⟩
  exact Set.toFinite _

theorem LowRank.quotient [Finite G] [Finite V] (h : LowRank ρ x r)
    (hi : Function.Injective ρ) (p : G →* T) (hp : Function.Surjective p) :
    (conjugatesOf (p x)).ncard ≤ Nat.card V ^ (2*r) :=
  (class_image p hp x).trans (h.bound hi)

end GI.Simple
