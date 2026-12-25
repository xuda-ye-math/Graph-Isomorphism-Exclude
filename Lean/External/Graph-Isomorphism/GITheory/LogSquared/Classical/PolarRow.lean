module

public import GITheory.LogSquared.Classical.Geometry
public import Mathlib.Tactic.Module

@[expose] public section

/-!
# Coordinate-free orthogonal rows and conjugation
-/

namespace GI.LogSquared.Classical.Polar
open scoped commutatorElement
open QuadraticMap Multiplicative

variable {G E : Type*} [Group G] [Group E]

open GI.Orthogonal
universe u
variable {F W : Type u} [Field F] [AddCommGroup W] [Module F W]
    {Q : QuadraticForm F W}

variable {x y v w : W} {a b : omegaGroup Q}

def IsRow (Q : QuadraticForm F W) (x v : W) (a : omegaGroup Q) : Prop :=
  ∀ z, a.val z = z + polar Q x z • v +
    (-(polar Q v z + polar Q x z * Q v)) • x

theorem isRow_slide [Finite F] [Finite W] (P : Plane Q)
    (hq : Q.polarBilin.Nondegenerate) (hd : 7 ≤ Module.finrank F W) (c : P.rest) :
    IsRow Q P.u c.val (slide P hq hd c) := by
  intro z
  rw [slide_apply,polar_comm Q c.val z]

namespace IsRow

theorem unique (ha : IsRow Q x v a) (hb : IsRow Q x v b) : a = b :=
  Subtype.ext (LinearEquiv.ext fun z => (ha z).trans (hb z).symm)

theorem fix (ha : IsRow Q x v a) (hx : polar Q x w = 0) (hv : polar Q v w = 0) :
    a.val w = w := by
  simp [ha w,hx,hv]

theorem conj (ha : IsRow Q x v a) (k : omegaGroup Q) :
    IsRow Q (k.val x) (k.val v) (MulAut.conj k a) := by
  have hi := (mem_group Q k.val).mp (Subgroup.commutator_le_self _ k.property)
  have hp (z t : W) : polar Q (k.val z) (k.val t) = polar Q z t := by
    simp only [polar,← map_add,hi]
  intro z
  obtain ⟨z,rfl⟩ := k.val.surjective z
  rw [MulAut.conj_apply]
  change k.val (a.val (k.val.symm (k.val z))) = _
  rw [k.val.symm_apply_apply,ha z,map_add,map_add,map_smul,map_smul,hp,hp,hi]

theorem stable (ha : IsRow Q x v a) {k : omegaGroup Q}
    (hx : k.val x = x) (hv : k.val v = v) : Commute k a := by
  have he := ha.conj k
  rw [hx,hv] at he
  have hm := he.unique ha
  rw [MulAut.conj_apply,mul_inv_eq_iff_eq_mul] at hm
  exact hm

theorem sum (ha : IsRow Q x v a) (hb : IsRow Q x w b)
    (hx : Q x = 0) (hv : polar Q x v = 0) (hw : polar Q x w = 0) :
    IsRow Q x (v+w) (a*b) := by
  intro z
  change a.val (b.val z) = _
  rw [ha,hb]
  simp only [polar_add_right,polar_add_left,polar_smul_right,polar_comm Q v x,
    polar_self,hx,hv,hw,QuadraticMap.map_add Q v w,smul_eq_mul]
  module

theorem turn {t : F} (ha : IsRow Q x (t • y) a) (hx : Q x = 0) (hy : Q y = 0) :
    IsRow Q y ((-t) • x) a := by
  intro z
  rw [ha]
  simp only [polar_smul_left,QuadraticMap.map_smul,hx,hy,smul_eq_mul]
  module

end IsRow

end GI.LogSquared.Classical.Polar
