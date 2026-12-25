module

public import GITheory.LogSquared.Classical.PolarQuiet
public import GITheory.LogSquared.Classical.ExactLift

@[expose] public section

/-!
# The two active heads and the spare head realize all lifting relations
-/

namespace GI.LogSquared.Classical.Polar
open scoped commutatorElement
open QuadraticMap Multiplicative

variable {G E : Type*} [Group G] [Group E]

open GI.Orthogonal
universe u
variable {F W : Type u} [Field F] [AddCommGroup W] [Module F W]
    {Q : QuadraticForm F W}
variable {V : Type u} [AddCommGroup V] [Module F V] {R : QuadraticForm F V}

namespace Frame
variable (A : Frame Q R) [Finite F] [Finite W]
    (hq : Q.polarBilin.Nondegenerate) (hd : 7 ≤ Module.finrank F W)
noncomputable section

def heads : Heads R (omegaGroup Q) where
  X := A.X hq hd
  Y := A.Y hq hd
  Z := A.Z hq hd
  R := A.spare hq hd
  g := A.g hq hd
  s := A.s hq hd
  H := A.H
  x_add v w := by
    have he := A.rowX hq hd (v+w)
    rw [map_add] at he
    exact he.unique ((A.rowX hq hd v).sum (A.rowX hq hd w) A.x.left
      (A.perpX v) (A.perpX w))
  y_add v w := by
    have he := A.rowY hq hd (v+w)
    rw [map_add] at he
    exact he.unique ((A.rowY hq hd v).sum (A.rowY hq hd w) A.y.left
      (A.perpY v) (A.perpY w))
  z_add a b := by
    have he := A.rowZ hq hd (a+b)
    rw [add_smul] at he
    exact he.unique ((A.rowZ hq hd a).sum (A.rowZ hq hd b) A.x.left
      (by rw [polar_smul_right,A.perp,smul_zero]) (by rw [polar_smul_right,A.perp,smul_zero]))
  cross v w := by
    have hz := A.rowZ hq hd (polar R v w)
    have h : polar R v w = polar Q (A.i v) (A.i w) := by
      simp only [polar,← map_add,A.value]
    rw [h] at hz
    rw [h]
    exact (A.rowX hq hd v).cross (A.rowY hq hd w) hz A.x.left A.y.left A.perp
      (A.perpY v) (A.perpX w) (A.perpY w)
  move v := by
    rw [← A.value]
    exact (A.rowX hq hd v).move (A.rowY hq hd v) (A.rowZ hq hd _) A.x.left A.y.left
      A.perp (A.perpX v) (A.perpY v) (A.gx hq hd) (A.gv hq hd v)
  shear := A.shear hq hd
  quiet_X := A.quietX hq hd
  quiet_Y := A.quietY hq hd
  quiet_Z := A.quietZ hq hd
  quiet_H := A.quietH hq hd
  conj_X h v := by
    have he := (A.rowX hq hd v).conj (A.H h)
    rw [(A.fixed h).1,A.action] at he
    exact he.unique (A.rowX hq hd _)
  conj_Y h v := by
    have he := (A.rowY hq hd v).conj (A.H h)
    rw [(A.fixed h).2.2.1,A.action] at he
    exact he.unique (A.rowY hq hd _)
  fix_g h := (A.rowG hq hd).stable (A.fixed h).2.2.1 (by rw [map_neg,(A.fixed h).2.1])

end
end Frame

end GI.LogSquared.Classical.Polar
