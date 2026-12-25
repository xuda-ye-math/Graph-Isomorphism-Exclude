module

public import GITheory.Group.Height.Outer.PSp.Lines.Centralizer
public import GITheory.Group.Simple.Factors

@[expose] public section

/-!
# Faithfulness of the induced action on projective lines

The action of an automorphism on all transvection lines determines it.
Indeed, the action on lines of each image group element is forced by
equivariance, and two lifts with the same action differ by a scalar.
-/

namespace GI.Height.OuterBudget.Symp

open GI.Symplectic

variable {F E T : Type*} [Field F] [Field E] [Algebra F E] [Group T] {ℓ : E →ₗ[F] F}

def Follows (q : Sp ℓ →* T) (e : MulAut T) (f : E × E → E × E) : Prop :=
  ∀ v c, ∃ b, e (q (scaled ℓ v c)) = q (scaled ℓ (f v) b)

variable {q : Sp ℓ →* T} {e e' : MulAut T} {f f' : E × E → E × E}

theorem Follows.mul (h : Follows q e f) (h' : Follows q e' f') :
    Follows q (e*e') (fun v => f (f' v)) := by
  intro v c
  obtain ⟨a,ha⟩ := h' v c
  obtain ⟨b,hb⟩ := h (f' v) a
  exact ⟨b,(congrArg e ha).trans hb⟩

theorem Follows.replace (h : Follows q e f)
    (hp : ∀ v, ∃ a : F, f v = a • f' v) : Follows q e f' := by
  intro v c
  obtain ⟨b,hb⟩ := h v c
  obtain ⟨a,ha⟩ := hp v
  exact ⟨b*a^2,by rw [hb,ha,scaled_smul]⟩

theorem Follows.inner (q : Sp ℓ →* T) (a : Sp ℓ) : Follows q (MulAut.conj (q a)) a.val := by
  intro v c
  refine ⟨c,?_⟩
  rw [MulAut.conj_apply,← map_inv,← map_mul,← map_mul,scaled_conjugate]

theorem Follows.equivariant (h : Follows q e f) (hℓ : ℓ 1 = 1)
    (hk : q.ker ≤ Subgroup.center (Sp ℓ)) {g a : Sp ℓ} (ha : e (q g) = q a)
    {v : E × E} (hv : v ≠ 0) (y : E × E) :
    pair ℓ (a.val (f v)) y = 0 ↔ pair ℓ (f (g.val v)) y = 0 := by
  obtain ⟨c,hc⟩ := h v 1
  obtain ⟨d,hd⟩ := h (g.val v) 1
  have cn : c ≠ 0 := by
    rintro rfl
    rw [scaled_zero,map_one] at hc
    exact project_ne_one hℓ q hk hv one_ne_zero ((map_eq_one_iff e e.injective).mp hc)
  have dn : d ≠ 0 := by
    rintro rfl
    rw [scaled_zero,map_one] at hd
    exact project_ne_one hℓ q hk ((map_ne_zero_iff _ g.val.injective).mpr hv) one_ne_zero
      ((map_eq_one_iff e e.injective).mp hd)
  have he := congrArg e (congrArg q (scaled_conjugate g v 1))
  rw [map_mul,map_mul,map_inv,map_mul,map_mul,map_inv,ha,hc,hd,← map_inv,
    ← map_mul,← map_mul,scaled_conjugate] at he
  rw [← commute_iff hℓ q hk cn one_ne_zero,← commute_iff hℓ q hk dn one_ne_zero,he]

theorem Follows.ext [IsSimpleGroup T] [Group.IsPerfect T]
    (h : Follows q e f) (h' : Follows q e' f) (hℓ : ℓ 1 = 1)
    (hq : Function.Surjective q) (hk : q.ker ≤ Subgroup.center (Sp ℓ))
    (hf : Function.Surjective f) (hz : f 0 = 0) : e = e' := by
  apply MulEquiv.ext
  intro x
  obtain ⟨g,rfl⟩ := hq x
  obtain ⟨a,ha⟩ := hq (e (q g))
  obtain ⟨b,hb⟩ := hq (e' (q g))
  rw [← ha,← hb]
  have hl (w : E × E) (hw : w ≠ 0) :
      ∃ c : F, c • w = (a⁻¹ * b).val w := by
    obtain ⟨v,rfl⟩ := hf w
    have hv : v ≠ 0 := fun he => hw (he.symm ▸ hz)
    obtain ⟨c,hc⟩ := line_of_orthogonal hℓ ((map_ne_zero_iff _ a.val.injective).mpr hw)
      (w := b.val (f v)) (fun y hy => (h'.equivariant hℓ hk hb.symm hv y).mpr
        ((h.equivariant hℓ hk ha.symm hv y).mp hy))
    refine ⟨c,?_⟩
    rw [Symplectic.mul_apply,hc,map_smul,← Symplectic.mul_apply,inv_mul_cancel]
    rfl
  obtain ⟨c,hc⟩ := linear_scalar (f := (a⁻¹*b).val.toLinearMap) hl
  have hs := scalar_central (a⁻¹*b) hc
  have ht : q (a⁻¹*b) ∈ Subgroup.center T := by
    apply Subgroup.mem_center_iff.mpr
    intro t
    obtain ⟨u,rfl⟩ := hq t
    rw [← map_mul,← map_mul,Subgroup.mem_center_iff.mp hs]
  rwa [Simple.center_bot,Subgroup.mem_bot,map_mul,map_inv,inv_mul_eq_one] at ht

end GI.Height.OuterBudget.Symp
