module

public import GITheory.Auxiliary.SingleExponential.Linearization.Augment

@[expose] public section

/-!
# The two coordinates of a matched lift

Conjugation moves the coefficient and the original linear action
moves the layer. The translation is multiplied by the new coefficient
so that both terms depend linearly on the input.
-/

noncomputable section
set_option autoImplicit false
namespace GI.Auxiliary.Radical.Layer

open Module MulOpposite GI.Auxiliary.Residue GI.Auxiliary.SingleExponential.Linearization

variable {F M G : Type*} [Field F] [Ring M] [Algebra F M] [Group G]
    {L : Layer F M}

namespace Lifts

variable (S : L.Lifts G) (s : L.Section) (w : L.V)

def twist (g : S.group) : End F L.base where
  toFun := (L.normalize (S.motion g)).inverse.change
  map_add' a b := map_add (L.normalize (S.motion g)).inverse.change a b
  map_smul' a b := by
    apply Subtype.ext
    let p := L.image (S.motion g)
    change (p⁻¹).val * (a • b.val) * p.val = a • ((p⁻¹).val * b.val * p.val)
    rw [mul_smul_comm,smul_mul_assoc]

theorem twist_apply (g : S.group) (c : L.base) :
    (S.twist g c).val =
      ((L.image (S.motion g))⁻¹).val * c.val * (L.image (S.motion g)).val := rfl

theorem twist_one (c : L.base) : S.twist 1 c = c := by
  apply Subtype.ext
  rw [twist_apply,map_one,map_one,inv_one,Units.val_one,one_mul,mul_one]

theorem twist_mul (g h : S.group) (c : L.base) :
    S.twist (g*h) c = S.twist h (S.twist g c) := by
  apply Subtype.ext
  simp only [twist_apply,map_mul,mul_inv_rev,Units.val_mul,mul_assoc]

theorem twist_product (g : S.group) (a b : L.base) :
    S.twist g (a*b) = S.twist g a * S.twist g b :=
  map_mul (L.normalize (S.motion g)).inverse.change _ _

theorem twist_unit (g : S.group) : S.twist g 1 = 1 :=
  map_one (L.normalize (S.motion g)).inverse.change

theorem move_left (g : S.group) (a : L.base) (x : L.V) :
    L.act (S.motion g) (s.actions.left a x) =
      s.actions.left (S.twist g a) (L.act (S.motion g) x) :=
  S.initial.act_left s (S.group_valid g) a x

theorem move_post (g : S.group) (a : L.base) (x : L.V) :
    L.act (S.motion g) (s.actions.post a x) =
      s.actions.post (S.twist g a) (L.act (S.motion g) x) :=
  S.initial.act_post s (S.group_valid g) a x

def total (g : S.group) : End F (↥L.base × L.V) :=
  let a := (S.twist g).comp (LinearMap.fst F L.base L.V)
  let b := (L.act (S.motion g)).comp (LinearMap.snd F L.base L.V)
  let f := LinearMap.applyₗ (R := F) (M₂ := L.V) (S.shift w (S.label g))
  a.prod (b + f.comp (s.actions.left.toLinearMap.comp a))

theorem total_pair (g : S.group) (c : L.base) (v : L.V) :
    S.total s w g (c,v) = (S.twist g c,L.act (S.motion g) v +
      s.actions.left (S.twist g c) (S.shift w (S.label g))) := rfl

end Lifts

end GI.Auxiliary.Radical.Layer
