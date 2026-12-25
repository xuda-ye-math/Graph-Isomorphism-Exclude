module

public import GITheory.Group.Height.Outer.Orthogonal.Odd.Projection
public import GITheory.Group.Orthogonal.Coordinates

@[expose] public section

/-!
# Lifting symplectic transformations

Each fiber of the polar projection contains exactly one vector of each
quadratic value. This gives a unique lift of each symplectic map.
Preservation of the polar form forces the lift to respect addition.
-/

namespace GI.Height.OuterBudget.Quad.OddSpace.Projection

open QuadraticMap GI.Symplectic GI.Orthogonal

variable {F E V : Type*} [Field F] [Field E] [Algebra F E]
  [AddCommGroup V] [Module F V] {Q : QuadraticForm F V} {ℓ : E →ₗ[F] F}
  (P : Projection Q ℓ)

theorem radical (x : V) (hx : P.p x = 0) (y : V) : polar Q x y = 0 := by
  rw [P.pairing,hx]
  simp [pair]

theorem unique (hQ : Q.radical = ⊥) {x y : V} (hp : P.p x = P.p y)
    (hq : Q x = Q y) : x = y := by
  have hr := P.radical (x - y) (by rw [map_sub,hp,sub_self])
  have he := QuadraticMap.map_add Q (x-y) y
  rw [sub_add_cancel,hq,hr,add_zero] at he
  have hz : Q (x-y) = 0 := add_right_cancel (he.symm.trans (zero_add _).symm)
  apply sub_eq_zero.mp
  apply (Submodule.eq_bot_iff _).mp hQ
  exact mem_radical_iff'.mpr ⟨hz,fun v => by rw [QuadraticMap.map_add Q,hr,hz,zero_add,add_zero]⟩

variable [Finite F]

theorem fiber (hQ : Q.radical = ⊥) (hc : (2 : F) = 0) (w : E × E) (a : F) :
    ∃ x, P.p x = w ∧ Q x = a := by
  obtain ⟨x,rfl⟩ := P.onto w
  obtain ⟨u,hu,hp⟩ := P.kernel
  have hr := P.radical u hp
  obtain ⟨b,hb⟩ := adjust hc (value_ne_zero hQ hu hr) hr x a
  exact ⟨b • u + x,by rw [_root_.map_add,_root_.map_smul,hp,smul_zero,zero_add],hb⟩

variable [Finite V]

theorem lift (hQ : Q.radical = ⊥) (hc : (2 : F) = 0) (g : Sp ℓ) :
    ∃ f : group Q, ∀ x, P.p (f.val x) = g.val (P.p x) := by
  choose f hp hq using fun x => P.fiber hQ hc (g.val (P.p x)) (Q x)
  have ha (x y : V) : f (x + y) = f x + f y := by
    apply P.unique hQ
    · rw [hp,_root_.map_add,_root_.map_add,_root_.map_add,hp,hp]
    rw [hq,QuadraticMap.map_add Q,QuadraticMap.map_add Q,hq,hq,P.pairing,P.pairing,hp,hp,
      preserve]
  have hs (c : F) (x : V) : f (c • x) = c • f x := by
    apply P.unique hQ
    · rw [hp,_root_.map_smul,_root_.map_smul,_root_.map_smul,hp]
    rw [hq,QuadraticMap.map_smul,QuadraticMap.map_smul,hq]
  have hi : Function.Injective f := by
    intro x y he
    apply P.unique hQ
    · apply g.val.injective
      rw [← hp,← hp,he]
    rw [← hq,← hq y,he]
  let m : V →ₗ[F] V := { toFun := f, map_add' := ha, map_smul' := hs }
  let e := LinearEquiv.ofBijective m ⟨hi,Finite.surjective_of_injective hi⟩
  exact ⟨⟨e,(mem_group _ _).mpr hq⟩,hp⟩

theorem liftHom (hQ : Q.radical = ⊥) (hc : (2 : F) = 0) :
    ∃ f : Sp ℓ →* group Q, Function.Injective f ∧
      ∀ g x, P.p ((f g).val x) = g.val (P.p x) := by
  choose f hf using P.lift hQ hc
  have hm (g k : Sp ℓ) : f (g * k) = f g * f k := by
    apply Subtype.ext
    apply LinearEquiv.ext
    intro x
    change (f (g*k)).val x = (f g).val ((f k).val x)
    apply P.unique hQ
    · rw [hf,hf,hf,Symplectic.mul_apply]
    rw [(mem_group _ _).mp (f _).property,(mem_group _ _).mp (f g).property,
      (mem_group _ _).mp (f k).property]
  refine ⟨MonoidHom.mk' f hm,?_,hf⟩
  intro g k he
  change f g = f k at he
  apply Symplectic.ext
  intro w
  obtain ⟨x,rfl⟩ := P.onto w
  rw [← hf,← hf,he]

end GI.Height.OuterBudget.Quad.OddSpace.Projection
