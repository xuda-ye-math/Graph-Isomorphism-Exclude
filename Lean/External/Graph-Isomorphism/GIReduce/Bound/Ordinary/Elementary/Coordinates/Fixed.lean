module

public import GIReduce.Bound.Ordinary.Elementary.Coordinates.Realize

@[expose] public section

/-!
# Tensor motion of a label stabilizer

The one and product identities descend separately through each
quotient. The descended motion is projective on every slot, while
the action obtained by transferring the original representation is
a genuine action on the entire tensor.
-/

noncomputable section

namespace GI.Vector.Coordinates.Decomposition.Scheme

open GI.FiniteAlgebra Module PiTensorProduct
open scoped TensorProduct

variable {F U G : Type} [Field F] [AddCommGroup U] [Module F U] [Group G]
    {ρ : LinearRight F G U} {D : Decomposition ρ} (S : D.Scheme)
    (a : Pieces.Label S.pieces)

def fixed : TensorMotion F (S.Slot a) (S.labels.stabilizer a) where
  π := D.motion.π.comp (S.labels.stabilizer a).subtype
  lift g x := S.localMap g.val g.property x
  one x v := by
    choose w hw using fun j => (S.pieces j).onto (a j) (v j)
    change S.localMap 1 (S.labels.act_one a) x (v (D.motion.π 1 x)) = v x
    rw [← hw,← hw x,S.localMap_eq,D.motion.one]
  mul g h x := by
    obtain ⟨c,hc⟩ := D.motion.mul g.val h.val x
    refine ⟨c,fun v => ?_⟩
    choose w hw using fun j => (S.pieces j).onto (a j) (v j)
    change S.localMap (g.val*h.val) (g*h).property x (v (D.motion.π (g.val*h.val) x)) =
      (c : F) • S.localMap h.val h.property x
        (S.localMap g.val g.property (D.motion.π h.val x) (v (D.motion.π g.val (D.motion.π h.val x))))
    erw [← hw,← hw (D.motion.π g.val _),S.localMap_eq (a := a) (b := a) (g := g.val) g.property,
      S.localMap_eq (a := a) (b := a) (g := h.val) h.property,
      S.localMap_eq (a := a) (b := a) (g := g.val*h.val) (g*h).property,hc,map_smul]

theorem fixed_slot (g : S.labels.stabilizer a) (x : D.X)
    (w : D.V (D.motion.π g.val x)) :
    (S.fixed a).lift g x ((S.pieces _).q (a _) w) =
      (S.pieces x).q (a x) (D.motion.lift g.val x w) :=
  S.localMap_eq g.property x w

theorem fixed_act (g : S.labels.stabilizer a) :
    ∃ c : Fˣ, ∀ v, (S.family.fixed a).act g v = (c : F) • (S.fixed a).operator g v := by
  obtain ⟨c,hc⟩ := D.acts g.val
  exact ⟨c,S.transfer g.property c hc⟩

end GI.Vector.Coordinates.Decomposition.Scheme
