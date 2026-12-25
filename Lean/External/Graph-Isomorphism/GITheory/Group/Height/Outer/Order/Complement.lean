module

public import GITheory.Group.Height.Outer.Orthogonal.Axis.Transitive

@[expose] public section

/-!
# The complementary block of an orthogonal isometry

An isometry fixing both axes pointwise is a block on the complement.
Transitivity on opposite pairs gives a decomposition into a derived
element, a torus element and such a block.
-/

namespace GI.Height.OuterBudget.Quad.Full

open GI.Orthogonal QuadraticMap

variable {F Z : Type*} [Field F] [AddCommGroup Z] [Module F Z]
    {R : QuadraticForm F Z}

def tailMap (R : QuadraticForm F Z) : group R →* group (form R) :=
  MonoidHom.mk' (fun g => ⟨block g.val,block_mem g.property⟩) (fun _ _ => rfl)

def includeOmega (R : QuadraticForm F Z) : Omega R →* group (form R) :=
  Subgroup.inclusion (Subgroup.commutator_le_self _)

noncomputable def torus (R : QuadraticForm F Z) (c : Fˣ) : group (form R) :=
  ⟨scale Z c,scale_mem R c⟩

theorem polar_eq (g : group (form R)) (x y : Model F Z) :
    polar (modelQ R) (g.val x) (g.val y) = polar (modelQ R) x y := by
  simp only [polar,modelQ_apply,← map_add,(mem_group _ _).mp g.property]

theorem fixed_block [Finite Z] (g : group (form R))
    (hl : g.val (left F Z) = left F Z) (hr : g.val (right F Z) = right F Z) :
    ∃ b : group R, tailMap R b = g := by
  let L : Z →ₗ[F] Z := (LinearMap.snd F (F × F) Z).comp
    (g.val.toLinearMap.comp (LinearMap.inr F (F × F) Z))
  have he (x : Z) : g.val ((0,0),x) = ((0,0),L x) := by
    have h₁ := polar_eq g ((0,0),x) (right F Z)
    have h₂ := polar_eq g (left F Z) ((0,0),x)
    rw [hr,Recognize.right_pair,Recognize.right_pair] at h₁
    rw [hl,Recognize.left_pair,Recognize.left_pair] at h₂
    exact Prod.ext (Prod.ext h₁ h₂) rfl
  have hi : Function.Injective L := by
    intro x y h
    have hw : g.val ((0,0),x) = g.val ((0,0),y) := by rw [he,he,h]
    exact congrArg Prod.snd (g.val.injective hw)
  let b := LinearEquiv.ofBijective L ⟨hi,Finite.surjective_of_injective hi⟩
  have hb : b ∈ group R := by
    apply (mem_group _ _).mpr
    intro x
    have h := (mem_group _ _).mp g.property ((0,0),x)
    rw [he] at h
    change R (L x) = R x
    simpa only [form,zero_mul,zero_add] using h
  refine ⟨⟨b,hb⟩,Subtype.ext (LinearEquiv.ext ?_)⟩
  rintro ⟨⟨x,y⟩,z⟩
  change ((x,y),L z) = g.val ((x,y),z)
  rw [show ((x,y),z) = x • left F Z + y • right F Z + ((0,0),z) by simp [left,right],
    map_add,map_add,map_smul,map_smul,hl,hr,he]
  simp [left,right]

theorem decompose [Finite F] [Finite Z] (hr : Regular R) (g : group (form R)) :
    ∃ (a : Omega R) (t : Fˣ) (b : group R),
      g = includeOmega R a * torus R t * tailMap R b := by
  have hp : polar (modelQ R) (g.val (left F Z)) (g.val (right F Z)) = 1 := by
    rw [polar_eq,Recognize.left_pair]
    rfl
  have h := (mem_group _ _).mp g.property
  obtain ⟨a,c,d,hc,_,hl,hr'⟩ := pair_transitive hr (g.val (left F Z)) (g.val (right F Z))
    (by rw [h]; simp [left,form]) (by rw [h]; simp [right,form]) (hp.trans_ne one_ne_zero)
  rw [hl,hr',polar_smul_left,polar_smul_right,Recognize.polar_preserve,
    Recognize.left_pair,show (right F Z).1.2 = 1 from rfl,smul_eq_mul,smul_eq_mul,mul_one] at hp
  let t := Units.mk0 c hc
  let w := includeOmega R a * torus R t
  have hw : w.val (left F Z) = g.val (left F Z) := by
    change a.val (scale Z t (left F Z)) = _
    rw [hl,← map_smul]
    simp [scale_apply,left,t]
  have hw' : w.val (right F Z) = g.val (right F Z) := by
    change a.val (scale Z t (right F Z)) = _
    rw [hr',← map_smul]
    have hd : c⁻¹ = d := inv_eq_of_mul_eq_one_right hp
    simp [scale_apply,right,t,hd]
  obtain ⟨b,hb⟩ := fixed_block (w⁻¹ * g)
    (by change w.val.symm (g.val _) = _; rw [← hw,w.val.symm_apply_apply])
    (by change w.val.symm (g.val _) = _; rw [← hw',w.val.symm_apply_apply])
  exact ⟨a,t,b,by change g = w * _; rw [hb,mul_inv_cancel_left]⟩

end GI.Height.OuterBudget.Quad.Full
