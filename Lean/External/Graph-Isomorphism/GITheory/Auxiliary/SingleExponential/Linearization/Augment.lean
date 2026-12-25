module

public import GITheory.Auxiliary.SingleExponential.Linearization.Covariance
public import GITheory.Auxiliary.Radical.Restriction

@[expose] public section

/-!
# A coefficient coordinate for the affine action

The projection onto the first summand keeps both coefficient
actions faithful. The slice over one contains the original affine
space and is preserved by matched lifts.
-/

noncomputable section
set_option autoImplicit false
namespace GI.Auxiliary.Radical.Layer

open Module MulOpposite GI.Auxiliary.Residue GI.Auxiliary.SingleExponential.Linearization

variable {F M G : Type*} [Field F] [Ring M] [Algebra F M] [Group G]
    {L : Layer F M}

namespace Section

variable (s : L.Section)

def augmented : Augmented L.base (↥L.base × L.V) where
  left := (LinearMap.prodMapAlgHom F L.base L.V).comp
    ((Algebra.lmul F L.base).prod s.actions.left)
  right := (LinearMap.prodMapAlgHom F L.base L.V).comp
    ((show (↥L.base)ᵐᵒᵖ →ₐ[F] End F L.base from Algebra.lsmul F F L.base).prod s.actions.right)
  commute c d x := Prod.ext (mul_assoc c x.1 d).symm (s.actions.mixed c d x.2)
  proj := LinearMap.fst F _ _
  point := (1,0)
  at_point := rfl
  proj_left _ _ := rfl
  proj_right _ _ := rfl

theorem augmented_left (c d : L.base) (v : L.V) :
    s.augmented.left c (d,v) = (c*d,s.actions.left c v) := rfl

theorem augmented_post (c d : L.base) (v : L.V) :
    s.augmented.post c (d,v) = (d*c,s.actions.post c v) := rfl

end Section

namespace Lifts

variable (S : L.Lifts G)

def group : Subgroup (G × L.motions) where
  carrier := {t | S.valid t.1 t.2}
  one_mem' := S.one
  mul_mem' := S.mul
  inv_mem' := S.inv

def picked (a : G) : S.group := ⟨(a,S.choose a),S.full a⟩

def label : S.group →* G := (MonoidHom.fst _ _).comp S.group.subtype

def motion : S.group →* L.motions := (MonoidHom.snd _ _).comp S.group.subtype

theorem picked_label (a : G) : S.label (S.picked a) = a := rfl

theorem group_valid (g : S.group) : S.valid (S.label g) (S.motion g) := g.property

end Lifts

end GI.Auxiliary.Radical.Layer
