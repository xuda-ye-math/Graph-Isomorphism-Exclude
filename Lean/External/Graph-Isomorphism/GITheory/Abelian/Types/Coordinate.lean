module

public import GITheory.Abelian.Types.Correlation

@[expose] public section

/-!
# Kernel projections onto individual component images

Over trivial top the blocks act separately. The image on each block is
exactly the corresponding original image. The original kernel embeds
modulo its kernel of action, projecting onto each factor.
-/

namespace GI.Abelian.Types.Projection

open GI.FiniteAlgebra GI.Vector.Affine Module GI.FiniteAlgebra.Solvable

variable {F G V Q : Type*} [Field F] [Group G] [Group Q]
    [AddCommGroup V] [Module F V] {H : Subgroup G} [H.Normal]
    (p : Projection H Q) (ρ : LinearRight F G V)

variable {ρ} in
abbrev Factor (a : Index ρ H) := (component a).left.range

def diagonal : H →* (p.top ρ).ker :=
  ((p.original ρ).comp H.subtype).codRestrict (p.top ρ).ker
    (fun g => MonoidHom.mem_ker.mpr ((p.maps_one _).mpr g.property))

theorem ker_stable (a : Index ρ H) : StableOn (p.linear ρ) (p.top ρ).ker (part a) := by
  intro z hz v hv
  have hm := p.moved_to ρ z a hv
  rwa [MonoidHom.mem_ker.mp hz,RightAction.act_one] at hm

abbrev block (a : Index ρ H) := restrict (p.ker_stable ρ a)

theorem block_eq (a : Index ρ H) (z : (p.top ρ).ker) (g : H)
    (he : ∀ v ∈ part a, (p.linear ρ).act z.val v = ρ.act g.val v) :
    (p.block ρ a).left z = (component a).left g := by
  apply inv_injective
  rw [← map_inv,← map_inv]
  apply LinearEquiv.ext
  intro v
  rw [LinearRight.left_apply,LinearRight.left_apply,inv_inv,inv_inv]
  exact Subtype.ext (he _ v.property)

def coordinate (a : Index ρ H) : (p.top ρ).ker →* Factor a :=
  (p.block ρ a).left.codRestrict (Factor a) fun z => by
    obtain ⟨g,hg,he⟩ := p.witness ρ z.val a
    have h : g ∈ H := (p.maps_one g).mp (hg.trans (MonoidHom.mem_ker.mp z.property))
    exact ⟨⟨g,h⟩,(p.block_eq ρ a z ⟨g,h⟩ fun v hv => (he v hv).symm).symm⟩

theorem coordinate_diag (a : Index ρ H) (g : H) :
    p.coordinate ρ a (p.diagonal ρ g) = (component a).left.rangeRestrict g := rfl

theorem diagonal_onto (a : Index ρ H) :
    Function.Surjective ((p.coordinate ρ a).comp (p.diagonal ρ)) :=
  (component a).left.rangeRestrict_surjective

def coordinates : (p.top ρ).ker →* (∀ a : Index ρ H, Factor a) :=
  MonoidHom.pi (p.coordinate ρ)

theorem coordinate_value (a : Index ρ H) (z : (p.top ρ).ker) (v : part a) :
    ((p.coordinates ρ z a).val.symm v).val = (p.linear ρ).act z.val v.val := rfl

theorem coordinates_injective [Finite V] : Function.Injective (p.coordinates ρ) := by
  intro z w he
  apply Subtype.ext
  refine p.ext_components ρ ((MonoidHom.mem_ker.mp z.property).trans
    (MonoidHom.mem_ker.mp w.property).symm) ?_
  intro a v hv
  exact congrArg (fun f : ∀ b : Index ρ H, Factor b => ((f a).val.symm ⟨v,hv⟩).val) he

end GI.Abelian.Types.Projection
