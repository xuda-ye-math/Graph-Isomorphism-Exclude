module

public import GITheory.Group.Height.Outer.Order.Count
public import GITheory.Group.Height.Outer.PSp.Solvable

@[expose] public section

/-!
# Counting outer classes of symplectic groups

A field automorphism and a multiplier determine the outer class of a
transvection-preserving automorphism. The index-two estimate also covers
the possible interchange of classes in dimension four in characteristic two.
-/

namespace GI.Height.OuterBudget.Symp

open GI.Symplectic GI.Simple
attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm

variable {F E T : Type*} [Field F] [Field E] [Algebra F E] [Group T]
    [IsSimpleGroup T] [Group.IsPerfect T] {ℓ : E →ₗ[F] F}
    (hℓ : ℓ 1 = 1) (q : Sp ℓ →* T) (hq : Function.Surjective q)
    (hk : q.ker ≤ Subgroup.center (Sp ℓ))

include hℓ hq hk

theorem same_outer {a b : MulAut T} {g f : E × E ≃ E × E}
    (ha : Follows q a g) (hb : Follows q b f) (hz : g 0 = 0)
    (he : ∀ x y, pair ℓ (g x) (g y) = pair ℓ (f x) (f y)) :
    QuotientGroup.mk' (inner T) a = QuotientGroup.mk' (inner T) b := by
  let r := f.symm.trans g
  have hr (x : E × E) : r (f x) = g x := by simp [r]
  have hi (x y) : pair ℓ (r x) (r y) = pair ℓ x y := by
    obtain ⟨u,rfl⟩ := f.surjective x
    obtain ⟨v,rfl⟩ := f.surjective y
    rw [hr,hr,he]
  obtain ⟨s,hs⟩ := lift_isometry hℓ r hi
  have hc : Follows q (MulAut.conj (q s) * b) g :=
    ((Follows.inner q s).mul hb).replace fun v => ⟨1,by rw [hs,hr,one_smul]⟩
  have heq := ha.ext hc hℓ hq hk g.surjective hz
  have h1 : QuotientGroup.mk' (inner T) (MulAut.conj (q s)) = 1 :=
    (QuotientGroup.eq_one_iff _).mpr ⟨q s,rfl⟩
  rw [heq,map_mul,h1,one_mul]

variable [Finite T] [Finite F] [Finite E]

theorem outer_count (hn : 2 ≤ Module.finrank F E) :
    Nat.card (Outer T) ≤ 2 * (Nat.card F)^2 := by
  let _ := Module.Finite.of_finite (R := F) (M := E)
  obtain ⟨U,hu,hr⟩ := recognize hℓ q hq hk
  obtain ⟨z,hz⟩ := OuterOrder.field_generator F
  let R (a : U) (x : F × F) : Prop :=
    ∃ (σ : RingAut F) (g : E × E ≃ E × E), σ z = x.1 ∧ Follows q a.val g ∧
      g 0 = 0 ∧ ∀ v w, pair ℓ (g v) (g w) = x.2 * σ (pair ℓ v w)
  refine (OuterOrder.card_onto _ (QuotientGroup.mk'_surjective (inner T)) U).trans
    (Nat.mul_le_mul hu ?_)
  rw [pow_two,← Nat.card_prod]
  apply OuterOrder.card_range _ R
  · intro a
    obtain ⟨σ,g,hg,ho⟩ := realization hℓ q hq hk hn a.val (hr _ a.property)
    obtain ⟨m,_,hm⟩ := multiplier hℓ ho
    exact ⟨(σ z,m),σ,g.toEquiv,rfl,hg,map_zero g,hm⟩
  rintro a b x ⟨σ,g,hσ,hg,h0,hm⟩ ⟨τ,f,hτ,hf,_,hn⟩
  have hst : σ = τ := hz (hσ.trans hτ.symm)
  exact same_outer hℓ q hq hk hg hf h0 (fun v w => by rw [hm,hn,hst])

theorem outer_degree {d : ℕ} (hn : 2 ≤ Module.finrank F E) (hd : EmbedsSym d T) :
    Nat.card (Outer T) ≤ d^5 := by
  have he := hd.field_size (LinearRoot.central _ (injective ℓ) q hk) (by decide)
  have hf : Nat.card F ≤ d^2 := by
    rw [pow_two]
    exact (Nat.card_le_card_of_injective _ (algebraMap F E).injective).trans
      (he.trans (Nat.mul_le_mul_right d hd.two_le))
  refine (outer_count hℓ q hq hk hn).trans ?_
  rw [show 5 = 2*2+1 by decide,pow_succ' d,pow_mul]
  exact Nat.mul_le_mul hd.two_le (Nat.pow_le_pow_left hf _)

end GI.Height.OuterBudget.Symp

namespace GI.Simple

universe v

theorem ProjectiveSymplectic.outer {T : Type*} [Group T] [Finite T] [IsSimpleGroup T]
    [Group.IsPerfect T] {d : ℕ} (h : ProjectiveSymplectic.{_,v} T) (hd : EmbedsSym d T) :
    Nat.card (Outer T) ≤ d^24 := by
  rcases h.linear_or_cover with hl|⟨F,E,_,_,_,_,_,ℓ,q,hℓ,hq,hk,hn⟩
  · exact hl.outer hd
  exact (Height.OuterBudget.Symp.outer_degree hℓ q hq hk hn hd).trans
    (Nat.pow_le_pow_right (by have := hd.two_le; omega) (by decide : 5 ≤ 24))

end GI.Simple
