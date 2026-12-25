module

public import GITheory.LogSquared.Classical.CentralPair
public import GITheory.Group.Orthogonal.Projective

@[expose] public section

/-!
# Three hyperbolic heads in a central extension
-/

namespace GI.LogSquared.Classical.Polar
open scoped commutatorElement
open QuadraticMap Multiplicative

variable {G E : Type*} [Group G] [Group E]

open GI.Orthogonal
universe u
variable {F W : Type u} [Field F] [AddCommGroup W] [Module F W]
    {Q : QuadraticForm F W}

structure Quiet (s : G) (R : F → G) (a : G) : Prop where
  fixed : Commute s a
  spare : ∀ t, Commute a (R t)

omit [Field F] in
theorem Quiet.mul {s : G} {R : F → G} {a b : G} (ha : Quiet s R a)
    (hb : Quiet s R b) : Quiet s R (a*b) :=
  ⟨ha.fixed.mul_right hb.fixed,fun t => (ha.spare t).mul_left (hb.spare t)⟩

structure Heads (Q : QuadraticForm F W) (G : Type*) [Group G] where
  X : W → G
  Y : W → G
  Z : F → G
  R : F → G
  g : G
  s : G
  H : omegaGroup Q →* G
  x_add : ∀ v w, X (v+w) = X v * X w
  y_add : ∀ v w, Y (v+w) = Y v * Y w
  z_add : ∀ a b, Z (a+b) = Z a * Z b
  cross : ∀ v w, ⁅X v,Y w⁆ = Z (polar Q v w)
  move : ∀ v, ⁅g,X v⁆ = Z (Q v) * Y v
  shear : ∀ a, MulAut.conj s (R a) = R a * Z a
  quiet_X : ∀ v, Quiet s R (X v)
  quiet_Y : ∀ v, Quiet s R (Y v)
  quiet_Z : ∀ t, Quiet s R (Z t)
  quiet_H : ∀ h, Quiet s R (H h)
  conj_X : ∀ h v, MulAut.conj (H h) (X v) = X (h.val v)
  conj_Y : ∀ h v, MulAut.conj (H h) (Y v) = Y (h.val v)
  fix_g : ∀ h, Commute (H h) g

namespace Heads
variable (B : Heads Q G) (D : Extension G E)

theorem silent {a : G} (ha : Quiet B.s B.R a) (t : F) : D.pair a (B.Z t) = 1 :=
  D.shear (ha.spare t) ha.fixed (B.shear t)

theorem quiet_lift {a b : E} {t : F} (ha : Quiet B.s B.R (D.π a))
    (hb : D.π b = B.Z t) : Commute a b := by
  rw [D.commute_iff,hb]
  exact B.silent D ha t

def C (v w : W) := D.pair (B.X v) (B.Y w)

theorem project_C (v w : W) : D.π (B.C D v w) = B.Z (polar Q v w) := by
  rw [C,D.project,B.cross]

theorem add_first (v w z : W) : B.C D (v+w) z = B.C D w z * B.C D v z := by
  unfold C
  rw [B.x_add]
  exact D.left _ _ _ (B.quiet_lift D (by rw [D.over]; exact B.quiet_X v) (B.project_C D w z))

theorem add_second (v w z : W) : B.C D v (w+z) = B.C D v w * B.C D v z := by
  unfold C
  rw [B.y_add]
  exact D.right _ _ _ (B.quiet_lift D (by rw [D.over]; exact B.quiet_Y w) (B.project_C D v z))

theorem invariant (h : omegaGroup Q) (v w : W) :
    B.C D (h.val v) (h.val w) = B.C D v w := by
  have hc := B.quiet_lift D (a := D.lift (B.H h)) (by rw [D.over]; exact B.quiet_H h)
    (B.project_C D v w)
  unfold C at hc
  have hh := D.transport (D.lift (B.H h)) (B.X v) (B.Y w)
  rw [D.over,B.conj_X,B.conj_Y,Extension.conj_fixed hc] at hh
  exact hh.symm

end Heads

end GI.LogSquared.Classical.Polar
