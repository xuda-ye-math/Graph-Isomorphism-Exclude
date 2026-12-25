module

public import GITheory.Abelian.Types.Coordinate

@[expose] public section

/-!
# Product structure of the kernel

Choosing separate trivial-top lifts yields every tuple of component
images. The same product description restricts to a point stabilizer.
-/

namespace GI.Abelian.Types.Projection

open GI.FiniteAlgebra GI.Vector.Affine Module GI.FiniteAlgebra.Solvable

variable {F G V Q : Type*} [Field F] [Group G] [Group Q]
    [AddCommGroup V] [Module F V] {H : Subgroup G} [H.Normal]
    (p : Projection H Q) (ρ : LinearRight F G V)

variable [Finite V]

section Family

variable [Fintype (Index ρ H)] (f : Index ρ H → H)

def family : (p.top ρ).ker :=
  ⟨p.stitch ρ 1 (fun a => (f a).val) (fun a => (p.maps_one _).mpr (f a).property),
    MonoidHom.mem_ker.mpr rfl⟩

theorem family_apply (a : Index ρ H) {v : V} (hv : v ∈ part a) :
    (p.linear ρ).act (p.family ρ f).val v = ρ.act (f a).val v :=
  p.stitch_act ρ 1 _ (fun a => (p.maps_one _).mpr (f a).property) a hv

theorem family_coordinate (a : Index ρ H) :
    p.coordinates ρ (p.family ρ f) a = (component a).left.rangeRestrict (f a) :=
  Subtype.ext (p.block_eq ρ a _ (f a) (fun _ => p.family_apply ρ f a))

def assemble : (Index ρ H → H) →* (p.top ρ).ker where
  toFun := p.family ρ
  map_one' := p.coordinates_injective ρ (by
    rw [map_one]
    funext a
    rw [p.family_coordinate]
    exact map_one _)
  map_mul' f g := p.coordinates_injective ρ (by
    rw [map_mul]
    funext a
    rw [Pi.mul_apply,p.family_coordinate,p.family_coordinate,p.family_coordinate]
    exact map_mul _ _ _)

end Family

theorem coordinates_surjective : Function.Surjective (p.coordinates ρ) := by
  intro y
  have := finite_index ρ H
  let _ := Fintype.ofFinite (Index ρ H)
  choose f hf using fun a => (component a).left.rangeRestrict_surjective (y a)
  exact ⟨p.family ρ f,funext fun a => (p.family_coordinate ρ f a).trans (hf a)⟩

noncomputable def kernelProduct :
    (p.top ρ).ker ≃* (∀ a : Index ρ H, Factor a) :=
  MulEquiv.ofBijective (p.coordinates ρ)
    ⟨p.coordinates_injective ρ,p.coordinates_surjective ρ⟩

variable {ρ} in
def point (a : Index ρ H) (x : V) : Subgroup (Factor a) where
  carrier := {g | g.val (column a x) = column a x}
  one_mem' := rfl
  mul_mem' := by
    intro g h hg hh
    change g.val (h.val _) = _
    rw [show h.val (column a x) = _ from hh]
    exact hg
  inv_mem' := by
    intro g hg
    change g.val.symm (column a x) = column a x
    exact g.val.symm_apply_eq.mpr (Eq.symm hg)

theorem fixed_iff (z : (p.top ρ).ker) (x : V) :
    (p.linear ρ).act z.val x = x ↔
      ∀ a : Index ρ H, p.coordinates ρ z a ∈ point a x := by
  change z.val ∈ p.seek ρ x x ↔ _
  rw [p.seek_iff,MonoidHom.mem_ker.mp z.property]
  apply forall_congr'
  intro a
  rw [RightAction.act_one,← p.coordinate_value]
  exact Subtype.val_inj.trans
    ((p.coordinates ρ z a).val.symm_apply_eq.trans eq_comm)

end GI.Abelian.Types.Projection
