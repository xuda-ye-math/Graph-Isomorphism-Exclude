module

public import GIReduce.LogSquared.Coordinates.LocalChoice

@[expose] public section

/-!
# The action on the additional labels is genuine
-/

namespace GI.LogSquared.Coordinates
open GI.FiniteAlgebra GI.Vector.Coordinates Module Submodule
open GI.LogSquared.Classical GI.LogSquared.Classical.Natural GI.LogSquared.Classical.Twist.Data

variable {E V : Type} [Field E] [AddCommGroup V] [Module E V]

noncomputable section

variable {G : Type} [Group G] {ρ : LinearRight E G V} {D : Decomposition ρ}

structure Refinement (D : Decomposition ρ) where
  tables : ∀ x, Option (LineTable E (D.V x))
  compatible : ∀ g x, Follows (D.motion.lift g x) (tables (D.motion.π g x)) (tables x)

namespace Refinement

variable [DecidableEq E] (R : Refinement D)

abbrev extra (x : D.X) := choice (R.tables x)
abbrev Labels := Pieces.Label R.extra

def send (l : R.Labels) (g : G) (x : D.X) : (R.extra x).I :=
  select (R.compatible g x) (l _)

theorem zero (l : R.Labels) (g : G) (x : D.X) (v : ∀ i, D.V i) :
    (R.extra x).q (R.send l g x) (D.motion.lift g x (v (D.motion.π g x))) = 0 ↔
    (R.extra (D.motion.π g x)).q (l (D.motion.π g x)) (v (D.motion.π g x)) = 0 :=
  select_zero (R.compatible g x) _ _

theorem send_one (l : R.Labels) (x : D.X) : R.send l 1 x = l x := by
  apply unique_choice
  intro t
  let v : ∀ i, D.V i := Function.update (fun _ => 0) x t
  have he := R.zero l 1 x v
  rw [D.motion.one,map_one,Equiv.Perm.one_apply] at he
  rw [show v x = t from Function.update_self ..] at he
  exact he.mp

private theorem smul_null {F U : Type} [Field F] [AddCommGroup U] [Module F U]
    (c : F) {u : U} (hu : u = 0) : c • u = 0 := by rw [hu,smul_zero]

theorem send_mul (l : R.Labels) (g h : G) (x : D.X) :
    R.send l (g*h) x = R.send (R.send l g) h x := by
  apply unique_choice
  intro t
  let y := D.motion.π (g*h) x
  let v : ∀ i, D.V i := Function.update (fun _ => 0) y ((D.motion.lift (g*h) x).symm t)
  have ht : D.motion.lift (g*h) x (v y) = t := by
    rw [show v y = _ from Function.update_self ..,LinearEquiv.apply_symm_apply]
  dsimp only [y] at ht
  intro hz
  have he := (R.zero l (g*h) x v).mp (by rw [ht]; exact hz)
  obtain ⟨c,hc⟩ := D.motion.mul g h x
  rw [← ht,hc,map_smul]
  rw [map_mul,Equiv.Perm.mul_apply] at he
  have hz' := (select_zero (R.compatible h x) (R.send l g (D.motion.π h x)) _).mpr
    ((R.zero l g _ v).mpr he)
  exact smul_null (U := (R.extra x).W (R.send (R.send l g) h x)) (c : E) hz'

end Refinement
end

end GI.LogSquared.Coordinates

