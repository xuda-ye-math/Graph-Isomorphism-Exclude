module

public import GITheory.Abelian.Types.Permutation

@[expose] public section

/-!
# A single supported domain for a homogeneous child

The label stabilizer preserves the union of all old parts supporting
the chosen component. Its action on that union together with its top
determines the joint top and component image.
-/

namespace GI.Abelian.Types.Layer

open GI.FiniteAlgebra GI.Vector.Affine Module GI.FiniteAlgebra.Solvable

variable {F G V M I X : Type*} [Field F] [Group G]
    [AddCommGroup V] [Module F V] [AddCommGroup M] [Module F M]
    {ρ : LinearRight F G V} {σ : LinearRight F G M} {H : Subgroup G}
    (L : Layer σ ρ H I)

namespace LocalPoints

variable {L} {Q : Type*} [Group Q] [H.Normal] [Finite V]
    (D : L.LocalPoints X) (p : Projection H Q) (hs : Semisimple ρ H)

variable {T : Type*} (u : Q →* Equiv.Perm T)

variable (a : Index ρ H)

def onSite : RightAction (stabilizer a) (D.Site a) where
  act x g := ⟨D.points.act x.val g.val,by
    rw [D.moves]
    have h := (L.transport hs a (D.owner x.val) g.val).mp x.property
    rwa [show (action ρ H).act a g.val = a from g.property] at h⟩
  act_one x := Subtype.ext (D.points.act_one x.val)
  act_mul x g k := Subtype.ext (D.points.act_mul x.val g.val k.val)

def direct : RightAction (stabilizer a) (T ⊕ D.Site a) :=
  (RightAction.ofPerm ((u.comp p.π).comp (stabilizer a).subtype)).sum (D.onSite hs a)

variable [Finite I] (hu : Function.Injective u)

include hu in
theorem direct_kernel : (D.direct p hs u a).toPerm.ker ≤ (send a).ker := by
  intro g hg
  have hf := ((D.direct p hs u a).ker_iff_fixed g).mp hg
  let r := (u.comp p.π).comp (stabilizer a).subtype
  have ht : ∀ t, (RightAction.ofPerm r).act t g = t :=
    fun t => Sum.inl.inj (hf (.inl t))
  rw [← RightAction.ker_iff_fixed,RightAction.toPerm_ofPerm,MonoidHom.mem_ker] at ht
  have hk := (p.maps_one g.val).mp (hu (ht.trans (map_one u).symm))
  let k : H := ⟨g.val,hk⟩
  have hm := D.fixes_component hs a k (fun x =>
    congrArg Subtype.val (show (D.onSite hs a).act x g = x from Sum.inr.inj (hf (.inr x))))
  have hx : k ∈ (kernelMap a).ker :=
    (kernelMap_kernel a).ge ((restrict_kernel _ _).mpr hm)
  exact MonoidHom.mem_ker.mpr (congrArg Subtype.val (MonoidHom.mem_ker.mp hx))

include hu in
theorem child_cover :
    ∃ f : (D.direct p hs u a).toPerm.range →* Local a, Function.Surjective f ∧
      ∀ g, f ((D.direct p hs u a).toPerm.rangeRestrict g) = send a g :=
  Simple.descend_range _ _ (joint a).rangeRestrict_surjective (D.direct_kernel p hs u a hu)

end LocalPoints

end GI.Abelian.Types.Layer
