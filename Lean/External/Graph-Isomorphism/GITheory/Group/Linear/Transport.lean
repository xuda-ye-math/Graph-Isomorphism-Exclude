module

public import GITheory.Group.Linear.Annihilator

@[expose] public section

/-!
# Permutation of maximal annihilators by conjugation
-/

namespace GI.Linear.Operators

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {H : Subgroup (V ≃ₗ[K] V)} (S : Operators H)

theorem image_ann (g : H) (x : V) :
    g.val.conj '' S.ann x = S.ann (g.val x) := by
  ext f
  constructor
  · rintro ⟨u,⟨hu,hx⟩,rfl⟩
    refine ⟨S.stable g _ hu,?_⟩
    rw [LinearEquiv.conj_apply_apply,LinearEquiv.symm_apply_apply,hx,map_zero]
  · rintro ⟨hf,hx⟩
    refine ⟨g.val.conj.symm f,⟨S.stable g⁻¹ f hf,?_⟩,g.val.conj.apply_symm_apply f⟩
    change g.val.symm (f (g.val x)) = 0
    rw [hx,map_zero]

def transport (g : H) (a : S.pieces) : S.pieces := by
  refine ⟨g.val.conj '' a.val,?_,?_⟩
  · obtain ⟨x,hx,he⟩ := a.property.1
    refine ⟨g.val x,fun hn => hx (g.val.injective (hn.trans (map_zero g.val).symm)),?_⟩
    rw [← he,S.image_ann]
  · rintro _ ⟨y,hy,rfl⟩ hs
    have he : g.val.conj '' S.ann (g.val.symm y) = S.ann y := by
      rw [S.image_ann,LinearEquiv.apply_symm_apply]
    rw [← he] at hs ⊢
    apply Set.image_mono
    exact a.property.2
      ⟨g.val.symm y,fun hn => hy (g.val.symm.injective (hn.trans (map_zero _).symm)),rfl⟩
      ((Set.image_subset_image_iff g.val.conj.injective).mp hs)

theorem transport_mul (g h : H) (a : S.pieces) :
    S.transport (g*h) a = S.transport g (S.transport h a) := by
  apply Subtype.ext
  change (g*h).val.conj '' a.val = g.val.conj '' (h.val.conj '' a.val)
  rw [Set.image_image]
  rfl

theorem transport_one (a : S.pieces) : S.transport 1 a = a := by
  apply Subtype.ext
  exact Set.image_id' _

def perm : H →* Equiv.Perm S.pieces where
  toFun g := {
    toFun := S.transport g
    invFun := S.transport g⁻¹
    left_inv := by
      intro a
      rw [← S.transport_mul,inv_mul_cancel,S.transport_one]
    right_inv := by
      intro a
      rw [← S.transport_mul,mul_inv_cancel,S.transport_one] }
  map_one' := Equiv.ext S.transport_one
  map_mul' g h := Equiv.ext (S.transport_mul g h)

theorem move (g : H) (a : S.pieces) {x : V} (hx : x ∈ S.space a) :
    g.val x ∈ S.space (S.perm g a) := by
  rw [S.mem_space,← S.image_ann]
  exact Set.image_mono hx

end GI.Linear.Operators
