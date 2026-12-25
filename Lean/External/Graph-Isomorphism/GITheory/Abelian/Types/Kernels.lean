module

public import GITheory.Abelian.Types.Copies
public import GITheory.Abelian.Types.Support
public import GITheory.Group.Simple.NormalImages

@[expose] public section

/-!
# The linear images of the normal subgroup

The action on a simple model and that on the whole isotypic component
have the same kernel. A supporter suffices to exhibit this image as a
section of its own local group. Moving a component identifies the full
component images by conjugation in the original group.
-/

namespace GI.Abelian.Types

open GI.FiniteAlgebra GI.Vector.Affine Module GI.FiniteAlgebra.Solvable

variable {F G V : Type*} [Field F] [Group G] [AddCommGroup V] [Module F V]
    {ρ : LinearRight F G V} {H : Subgroup G} {U W : Submodule F V}

theorem restrict_kernel (hu : StableOn ρ H U) (g : H) :
    g ∈ (restrict hu).left.ker ↔ ∀ x ∈ U, ρ.act g.val x = x := by
  rw [← Subgroup.inv_mem_iff,MonoidHom.mem_ker]
  have he (x : U) : ((restrict hu).left g⁻¹ x).val = ρ.act g.val x.val := by
    rw [LinearRight.left_apply,inv_inv]
    rfl
  constructor
  · intro h x hx
    exact (he ⟨x,hx⟩).symm.trans (by rw [h]; rfl)
  · intro h
    exact LinearEquiv.ext fun x => Subtype.ext ((he x).trans (h _ x.property))

theorem restrict_simple (hu : Constituent ρ H U) : (restrict hu.stable).Simple := by
  intro W hw
  have hs : StableOn ρ H (W.map U.subtype) := by
    rintro g hg _ ⟨x,hx,rfl⟩
    exact ⟨_,hw ⟨g,hg⟩ ⟨x,hx,rfl⟩,rfl⟩
  rcases hu.minimal _ hs (U.map_subtype_le W) with h|h
  · exact Or.inl (Submodule.map_injective_of_injective U.subtype_injective
      (h.trans (Submodule.map_bot _).symm))
  · exact Or.inr (Submodule.map_injective_of_injective U.subtype_injective
      (h.trans (by rw [Submodule.map_top,Submodule.range_subtype])))

theorem images_equiv {X Y Z : Type*} [Group X] [Group Y] [Group Z]
    (f : X →* Y) (t : X →* Z) (h : f.ker = t.ker) :
    Nonempty (f.range ≃* t.range) :=
  ⟨(QuotientGroup.quotientKerEquivRange f).symm.trans
    ((QuotientGroup.quotientMulEquivOfEq h).trans (QuotientGroup.quotientKerEquivRange t))⟩

variable [Finite V]

abbrev image (a : Index ρ H) := (component a).left.range

theorem kernel_eq (hs : Semisimple ρ H) (a : Index ρ H) :
    (component a).left.ker = (model a).left.ker := by
  ext g
  rw [component,model,restrict_kernel,restrict_kernel]
  refine ⟨fun h x hx => h x ((simple_spec a).2 hx),?_⟩
  intro h
  have hl : hull ρ H (simple a) ≤ (ρ.act g.val - 1).ker := by
    refine iSup_le fun A => ?_
    rintro _ ⟨x,hx,rfl⟩
    rw [LinearMap.mem_ker,LinearMap.sub_apply,one_apply_eq_self,
      ← respects_of_mem (U := simple a) A.property _ g.property _ hx,h x hx,sub_self]
  rw [hull_eq hs a (simple_spec a).1 (simple_spec a).2] at hl
  exact fun x hx => sub_eq_zero.mp (LinearMap.mem_ker.mp (hl hx))

theorem image_equiv (hs : Semisimple ρ H) (a : Index ρ H) :
    Nonempty (image a ≃* (model a).left.range) :=
  images_equiv _ _ (kernel_eq hs a)

theorem irreducible (a : Index ρ H) :
    GI.Linear.Irreducible (model a).left.range.subtype := by
  have := Submodule.nontrivial_iff_ne_bot.mpr (simple_spec a).1.nonzero
  exact (model a).left_simple (restrict_simple (simple_spec a).1)

variable {M : Type*} [AddCommGroup M] [Module F M] {σ : LinearRight F G M}
    {S : Submodule F M} {X : Type*} [Group X]

theorem Occurs.image_section (hs : Semisimple ρ H) {a : Index ρ H} (h : Occurs σ S a)
    (π : H →* X) (hk : ∀ g ∈ π.ker, ∀ x ∈ S, σ.act g.val x = x) :
    IsSection X (image a) := by
  obtain ⟨A,hA,_,f,hf,he⟩ := h
  have he' : π.ker ≤ (component a).left.rangeRestrict.ker := by
    rw [MonoidHom.ker_rangeRestrict,kernel_eq hs]
    intro g hg
    apply (restrict_kernel _ _).mpr
    intro x hx
    obtain ⟨v,hv,rfl⟩ := he.ge hx
    rw [← hf g.val g.property v hv,hk g hg _ (hA hv)]
  obtain ⟨q,hq,_⟩ := Simple.descend_range π _ (component a).left.rangeRestrict_surjective he'
  exact ⟨π.range,q,hq⟩

variable [H.Normal]

omit [Finite V] in

theorem image_conjugate (a : Index ρ H) (g : G) (x : H) :
    x ∈ (component a).left.ker ↔
    MulAut.conjNormal g⁻¹ x ∈ (component ((action ρ H).act a g)).left.ker := by
  rw [component,component,restrict_kernel,restrict_kernel,← move]
  have he (v : V) : ρ.act (MulAut.conjNormal g⁻¹ x).val (ρ.act g v) =
      ρ.act g (ρ.act x.val v) := by
    rw [MulAut.conjNormal_apply,inv_inv,← ρ.act_mul,← ρ.act_mul,← mul_assoc,
      mul_inv_cancel_left]
  constructor
  · rintro h _ ⟨v,hv,rfl⟩
    rw [he,h _ hv]
  · intro h v hv
    exact (ρ.bijective g).1 ((he v).symm.trans (h _ ⟨v,hv,rfl⟩))

omit [Finite V] in
theorem image_iso (hs : ρ.Simple) (a b : Index ρ H) : Nonempty (image a ≃* image b) := by
  obtain ⟨g,rfl⟩ := transitive H hs a b
  let f := (component ((action ρ H).act a g)).left
  let e : MulAut H := MulAut.conjNormal g⁻¹
  have he : (component a).left.ker = (f.comp e.toMonoidHom).ker :=
    SetLike.ext fun x => image_conjugate a g x
  have hr : (f.comp e.toMonoidHom).range = f.range := by
    have ht : e.toMonoidHom.range = ⊤ := MonoidHom.range_eq_top.mpr e.surjective
    rw [MonoidHom.range_comp,ht,Subgroup.map_top]
  obtain ⟨i⟩ := images_equiv _ _ he
  exact ⟨i.trans (MulEquiv.subgroupCongr hr)⟩

end GI.Abelian.Types
