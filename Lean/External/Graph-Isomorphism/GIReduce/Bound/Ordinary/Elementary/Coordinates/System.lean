module

public import GIReduce.Bound.Ordinary.Elementary.Coordinates.Fixed
public import GIReduce.Bound.Ordinary.Elementary.Coordinates.FourScalar

@[expose] public section

/-!
# Moving single-copy labels and the induced fourth-power scheme

It suffices to give single-copy quotient data at each slot and
transport of its kernels. The resulting fourth-power scheme carries
a completely explicit right action on four choices per slot.
-/

noncomputable section

namespace GI.Vector.Coordinates.Decomposition

open GI.FiniteAlgebra GI.Vector.Affine.Frame Module
open scoped TensorProduct

variable {F U G : Type} [Field F] [AddCommGroup U] [Module F U] [Group G]
    {ρ : LinearRight F G U} (D : Decomposition ρ)

structure System where
  pieces : ∀ x, Pieces F (D.V x)
  move : ∀ g x, (pieces (D.motion.π g x)).I → (pieces x).I
  one : ∀ x (v : Pieces.Label pieces), move 1 x (v (D.motion.π 1 x)) = v x
  mul : ∀ g h x (v : Pieces.Label pieces),
    move (g*h) x (v (D.motion.π (g*h) x)) =
      move h x (move g (D.motion.π h x) (v (D.motion.π g (D.motion.π h x))))
  carry : ∀ g x a v, (pieces (D.motion.π g x)).q a v = 0 →
    (pieces x).q (move g x a) (D.motion.lift g x v) = 0

namespace System

variable {D} (T : D.System)

def scheme : D.Scheme where
  pieces := T.pieces
  labels :=
    { act := fun v g x => T.move g x (v (D.motion.π g x))
      act_one := fun v => funext fun x => T.one x v
      act_mul := fun v g h => funext fun x => T.mul g h x v }
  carry _ g x := T.carry g x _

abbrev Label := ∀ x, Fin 4 → (T.pieces x).I

def labels : RightAction G T.Label where
  act v g x j := T.move g x (v (D.motion.π g x) j)
  act_one v := funext fun x => funext fun j => T.one x (fun y => v y j)
  act_mul v g h := funext fun x => funext fun j => T.mul g h x (fun y => v y j)

abbrev four : D.fourth.Scheme where
  pieces := fun x : D.X => (T.pieces x).four
  labels := T.labels
  carry := fun (a : T.Label) g (x : D.X) =>
    (T.pieces _).four_carry (T.pieces x) (D.motion.lift g x)
      (a (D.motion.π g x)) (T.labels.act a g x)
      (fun j => T.carry g x (a (D.motion.π g x) j))

theorem mem_stabilizer (a : T.Label) (g : G) :
    g ∈ T.labels.stabilizer a ↔
      ∀ x j, T.move g x (a (D.motion.π g x) j) = a x j := by
  rw [RightAction.mem_stabilizer]
  exact ⟨fun h x j => congrFun (congrFun h x) j,
    fun h => funext fun x => funext fun j => h x j⟩

theorem count (r : ℕ)
    (hr : ∀ x, Fintype.card (T.pieces x).I ≤ finrank F (D.V x) ^ r) :
    Fintype.card T.Label ≤ finrank F U ^ (r*4) := by
  have h := T.four.count r (fun x : D.X => (T.pieces x).four_size r (hr x))
  rw [FourthPower.dimension,← pow_mul,mul_comm] at h
  exact h

theorem slot (a : T.Label) (g : T.labels.stabilizer a) (x : D.X)
    (v : FourthPower.Space F (D.V (D.motion.π g.val x))) :
    (T.four.fixed a).lift g x ((T.pieces _).four.q (a _) v) =
      (T.pieces x).four.q (a x) (Coordinates.fourth F (D.motion.lift g.val x) v) :=
  T.four.fixed_slot a g x v

end System
end GI.Vector.Coordinates.Decomposition
