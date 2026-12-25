module

public import GITheory.Auxiliary.SingleExponential.Linearization.LinearPart

@[expose] public section

/-!
# A genuine linear action on the augmented layer

The cocycle is central for the two coefficient actions. This is
exactly the equality needed for compatibility on the right.
-/

noncomputable section
set_option autoImplicit false
namespace GI.Auxiliary.Radical.Layer

open Module MulOpposite GI.Auxiliary.Residue GI.Auxiliary.SingleExponential.Linearization

variable {F M G : Type*} [Field F] [Ring M] [Algebra F M] [Group G]
    {L : Layer F M}

namespace Lifts

variable (S : L.Lifts G) (s : L.Section) (w : L.V)
variable [Finite M] (hw : L.linear w = L.delta)

include hw in
theorem total_one (x : ↥L.base × L.V) : S.total s w 1 x = x := by
  obtain ⟨c,v⟩ := x
  rw [total_pair,S.twist_one,map_one,map_one,L.act_one,S.shift_one w hw,map_zero,add_zero]

include hw in
theorem total_mul (g h : S.group) (x : ↥L.base × L.V) :
    S.total s w (g*h) x = S.total s w h (S.total s w g x) := by
  obtain ⟨c,v⟩ := x
  rw [total_pair,total_pair,total_pair,S.twist_mul,map_mul,map_mul,L.act_mul,
    S.shift_mul w hw _ (S.group_valid h),map_add,map_add,S.move_left,add_assoc]

omit [Finite M] in
theorem total_first (g : S.group) (c : L.base) (x : ↥L.base × L.V) :
    S.total s w g (s.augmented.left c x) =
      s.augmented.left (S.twist g c) (S.total s w g x) := by
  obtain ⟨d,v⟩ := x
  rw [s.augmented_left,total_pair,total_pair,s.augmented_left,S.twist_product,
    S.move_left,s.actions.left_mul,map_add]

omit [Finite M] in
include hw in
theorem total_second (g : S.group) (c : L.base) (x : ↥L.base × L.V) :
    S.total s w g (s.augmented.post c x) =
      s.augmented.post (S.twist g c) (S.total s w g x) := by
  obtain ⟨d,v⟩ := x
  rw [s.augmented_post,total_pair,total_pair,s.augmented_post,S.twist_product,
    S.move_post,s.actions.left_mul,map_add,S.central w hw s _ _,s.actions.mixed]

def action : s.augmented.Action (↥S.group) where
  residue := L.image.comp S.motion
  normal _ := L.normalize _
  move := S.total s w
  one := S.total_one s w hw
  mul := S.total_mul s w hw
  first := S.total_first s w
  second := S.total_second s w hw
  project _ _ := rfl

theorem action_at (g : S.group) (x : L.V) :
    (S.action s w hw).move g (1,x) =
      (1,L.act (S.motion g) x + S.shift w (S.label g)) := by
  change S.total s w g (1,x) = _
  rw [total_pair,S.twist_unit,s.actions.left_one]

theorem at_source (g : S.group) (y : L.V) :
    (S.action s w hw).move g (1,-w) = (1,y) ↔
      S.hits w (S.label g) (S.motion g) y := by
  rw [S.action_at,Prod.mk.injEq,and_iff_right rfl]
  rfl

end Lifts

end GI.Auxiliary.Radical.Layer
