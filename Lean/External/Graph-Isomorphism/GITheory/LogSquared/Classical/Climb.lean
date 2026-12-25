module

public import GITheory.LogSquared.Classical.Track

@[expose] public section

/-!
# One step back up the chain

Fixing the removed hyperbolic pairs gives a preimage in the next
group. The remaining marks then impose exactly the equivariance
needed for the map already constructed there.
-/

namespace GI.LogSquared.Classical.Twist.Data
open TensorProduct Module
universe u

variable {K : Type u} [Field K] {G H L : Type*} [Group G] [Group H] [Group L]
    {X V Y : Type*} [AddCommGroup X] [Module K X] [AddCommGroup V] [Module K V]
    [Nontrivial V] [AddCommGroup Y] [Module K Y] {A : Type*} [MulAction G A]
    {W : Type u} [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    {U Z : Type} [AddCommGroup U] [AddCommGroup Z] [Fintype U] [MulAction G U]
    {ℓ q a j t : ℕ}

theorem Track.step (ι : H →* G) (κ : L →* H) (ρ : H →* (X ≃ₗ[K] X))
    (β : L →* (V ≃ₗ[K] V)) (τ : L →* (Y ≃ₗ[K] Y)) (σ : G →* (W ≃ₗ[K] W))
    (F : Factors U Z ℓ σ) (hU : Marked G A U 2)
    (v : Fin a → A) (hv : ∀ g, (∀ i, ι g • v i = v i) → ∃ l, κ l = g)
    (P : X →ₗ[K] V ⊗[K] Y) (hp : Function.Surjective P)
    (he : ∀ l x, P (ρ (κ l) x) = TensorProduct.congr (β l) (τ l) (P x))
    (T : V →ₗ[K] W) (ht : Function.Injective T)
    (hb : ∀ l x, T (β l x) = σ (ι (κ l)) (T x))
    (hq : 0 < q) (ha : a ≤ 4) (hd : q^j ≤ (finrank K V)^2)
    (hc : finrank K V * finrank K Y ≤ finrank K X)
    (tail : Track A (ι.comp κ) τ ℓ q a j t) :
    Track A ι ρ ℓ q a (j+a) (t+1) := by
  obtain ⟨hr,hw,B,C,_,_,_,_,D,_,_,_,δ,⟨R⟩,hB,n,u,M,hn,hm,hi⟩ := tail
  refine ⟨by rw [Nat.mul_succ]; omega,step_size hq ha hr hd hc hw,
    U × B,Z × C,inferInstance,inferInstance,inferInstance,inferInstance,W ⊗[K] D,
    inferInstance,inferInstance,inferInstance,tensorAction σ δ,⟨F.join σ δ R⟩,?_,
    a+n,Fin.append v u,composeStep P T M,by omega,step_nonzero P T M hp ht hm,?_⟩
  · rw [show 2*(t+1) = 2+2*t by omega]
    exact hU.prod hB
  intro g hg x
  obtain ⟨l,rfl⟩ := hv g (fun k => by simpa only [Fin.append_left] using hg (Fin.castAdd n k))
  have hu : ∀ k, (ι.comp κ) l • u k = u k := fun k => by
    simpa only [Fin.append_right,MonoidHom.comp_apply] using hg (Fin.natAdd a k)
  exact step_equivariant P T M _ _ _ _ _ (he l) (hb l) (hi l hu) x

end GI.LogSquared.Classical.Twist.Data
