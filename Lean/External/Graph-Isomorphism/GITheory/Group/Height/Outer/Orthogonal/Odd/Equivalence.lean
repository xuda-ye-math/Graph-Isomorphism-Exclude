module

public import GITheory.Group.Height.Outer.Orthogonal.Odd.Lift
public import GITheory.Group.Height.Outer.PSp.Recognize.Form

@[expose] public section

/-!
# The orthogonal group in odd dimension and characteristic two

Every quadratic isometry preserves the polar pairing, so it descends
to the extension plane. The lift homomorphism therefore exhausts the
full orthogonal group.
-/

namespace GI.Height.OuterBudget.Quad.OddSpace

open GI.Symplectic GI.Orthogonal GI.Height.OuterBudget.Symp

variable {F E V : Type*} [Field F] [Field E] [Algebra F E]
  [AddCommGroup V] [Module F V] {Q : QuadraticForm F V} {ℓ : E →ₗ[F] F}

namespace Projection

variable (P : Projection Q ℓ)

theorem pairing_image (f : group Q) (x y : V) :
    pair ℓ (P.p (f.val x)) (P.p (f.val y)) = pair ℓ (P.p x) (P.p y) := by
  have h := (mem_group _ _).mp f.property
  rw [← P.pairing,← P.pairing,QuadraticMap.polar,QuadraticMap.polar,← map_add,h,h,h]

theorem compatible (hℓ : ℓ 1 = 1) (f : group Q) {x y : V} (he : P.p x = P.p y) :
    P.p (f.val x) = P.p (f.val y) := by
  apply LinearMap.ker_eq_bot.mp (form_nondeg hℓ).ker_eq_bot
  apply LinearMap.ext
  intro z
  obtain ⟨v,rfl⟩ := P.onto z
  obtain ⟨v,rfl⟩ := f.val.surjective v
  rw [form_apply,form_apply,P.pairing_image,P.pairing_image,he]

variable [Finite E]

theorem descend (hℓ : ℓ 1 = 1) (f : group Q) :
    ∃ g : Sp ℓ, ∀ x, P.p (f.val x) = g.val (P.p x) := by
  obtain ⟨s,hs⟩ := P.p.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr P.onto)
  have hs' (w) : P.p (s w) = w := LinearMap.congr_fun hs w
  let g := P.p.comp (f.val.toLinearMap.comp s)
  have hg (w z) : pair ℓ (g w) (g z) = pair ℓ w z := by
    change pair ℓ (P.p (f.val (s w))) (P.p (f.val (s z))) = _
    rw [P.pairing_image,hs',hs']
  have hi : Function.Injective g := by
    intro w z he
    apply LinearMap.ker_eq_bot.mp (form_nondeg hℓ).ker_eq_bot
    apply LinearMap.ext
    intro u
    rw [form_apply,form_apply,← hg,← hg z,he]
  let e := LinearEquiv.ofBijective g ⟨hi,Finite.surjective_of_injective hi⟩
  exact ⟨⟨e,hg⟩,fun x => P.compatible hℓ f (hs' (P.p x)).symm⟩

variable [Finite F] [Finite V]

include P in
theorem equiv (hQ : Q.radical = ⊥) (hc : (2 : F) = 0) (hℓ : ℓ 1 = 1) :
    Nonempty (Sp ℓ ≃* group Q) := by
  obtain ⟨f,hi,hf⟩ := P.liftHom hQ hc
  refine ⟨MulEquiv.ofBijective f ⟨hi,?_⟩⟩
  intro k
  obtain ⟨g,hg⟩ := P.descend hℓ k
  refine ⟨g,Subtype.ext (LinearEquiv.ext fun x => P.unique hQ ?_ ?_)⟩
  · rw [hf,hg]
  rw [(mem_group _ _).mp (f g).property,(mem_group _ _).mp k.property]

end Projection

theorem equivalence [Finite F] [Finite E] [Finite V]
    (hQ : Q.radical = ⊥) (hc : (2 : F) = 0) (hℓ : ℓ 1 = 1)
    (hd : Module.finrank F V = 2 * Module.finrank F E + 1) :
    Nonempty (Sp ℓ ≃* group Q) := by
  let _ := Module.Finite.of_finite (R := F) (M := E)
  obtain ⟨P⟩ := projection hQ hc hd (Module.finBasis F E) hℓ
  exact P.equiv hQ hc hℓ

end GI.Height.OuterBudget.Quad.OddSpace
