module

public import GITheory.Auxiliary.SingleExponential.Components.Synchronization.Arrows.Evaluate

@[expose] public section

/-!
# The center stabilizer acts semilinearly on the ordered fiber
-/

noncomputable section
set_option autoImplicit false

namespace GI.Auxiliary.SingleExponential.Components.Synchronization.Arrows

open GI.Auxiliary.Residue GI.Auxiliary.SingleExponential.Operators
open GI.Auxiliary.SingleExponential.Components.Subfields
open Ideals Aggregate Module SmallRoot GI.FiniteAlgebra

variable {F G W : Type} [Field F] [Group G] [Ring W] [Algebra F W] [Finite W]
    {P R : Family F G W} {x y : W} {d : Hand} {s : ℕ}
    {A : Demand P R x y d} {i : (vertex P R d).Center} {N : Subgroup G} {k : ℕ}

namespace Fiber

variable (T : Fiber A i N k) (B : Pencils A s)

local notation "K" => Subalgebra.center F (Corner i)

variable (p : N ≤ (vertex P R d).labels.stabilizer i)

/-- The scalar motion on a subgroup preserving one corner. -/
def fieldMotion : N →* (K ≃+* K) where
  toFun g := {
    toFun r := ⟨(vertex P R d).motion.pull (p g.property) r.val,pull_center_mem (vertex P R d).motion (p g.property) r.property⟩
    invFun r := ⟨((vertex P R d).motion.pull (p g.property)).symm r.val,
      (mem_center_map_iff ((vertex P R d).motion.pull (p g.property)).symm r.val).mpr r.property⟩
    left_inv r := Subtype.ext (((vertex P R d).motion.pull (p g.property)).symm_apply_apply r.val)
    right_inv r := Subtype.ext (((vertex P R d).motion.pull (p g.property)).apply_symm_apply r.val)
    map_mul' _ _ := Subtype.ext (map_mul ((vertex P R d).motion.pull (p g.property)) _ _)
    map_add' _ _ := Subtype.ext (map_add ((vertex P R d).motion.pull (p g.property)) _ _) }
  map_one' := RingEquiv.ext fun r => Subtype.ext (pull_one_center (vertex P R d).motion i r.property)
  map_mul' g h := RingEquiv.ext fun r =>
    Subtype.ext (pull_chain_center (vertex P R d).motion (p g.property) (p h.property) r.property)

theorem fieldMotion_apply (g : N) (r : K) :
    (fieldMotion p g r).val = (vertex P R d).motion.pull (p g.property) r.val := rfl

theorem link_center {j l : Fin k} {g : N} (e : T.action.act j g = l) (r : K) :
    T.link e r.val = (fieldMotion p g r).val := by
  let v := eqUnit (F := F) (T.center j) (A.rules.U (T.z j) g.val)
  change eqAlg (F := F) (T.center j)
    (carry A.rules ((T.move j g).symm.trans (congrArg T.z e))
      (eqAlg (F := F) (T.center l).symm r.val)) = _
  rw [carry_apply,map_mul,map_mul,eqAlg_pull _ (T.center j) (T.center l),
    eqAlg_apply_symm,← eqUnit_val,← eqUnit_val,map_inv]
  change v.val * (fieldMotion p g r).val * (v⁻¹).val = _
  rw [← (fieldMotion p g r).property.comm,mul_assoc,Units.mul_inv,mul_one]

theorem link_semilinear {j l : Fin k} {g : N} (e : T.action.act j g = l)
    (r : K) (t : Corner i) : T.link e (r • t) = fieldMotion p g r • T.link e t := by
  change T.link e (r.val * t) = (fieldMotion p g r).val * T.link e t
  rw [map_mul,T.link_center p e r]

def movingMap (g : N) : T.Space B →ₗ[F] T.Space B where
  toFun t := (fieldMotion p g⁻¹ t.1,T.reverse B g⁻¹ t.2)
  map_add' t v := Prod.ext (map_add _ _ _) (T.reverse_add B _ t.2 v.2)
  map_smul' r t := Prod.ext (Subtype.ext (map_smul ((vertex P R d).motion.pull (p (g⁻¹).property)) r t.1.val))
    (T.reverse_smul B _ r t.2)

def moving : LinearRight F N (T.Space B) where
  act := T.movingMap B p
  act_one t := by
    change (fieldMotion p (1 : N)⁻¹ t.1,T.reverse B (1 : N)⁻¹ t.2) = t
    rw [inv_one,T.reverse_one,map_one]
    rfl
  act_mul g h t := by
    change (fieldMotion p (g*h)⁻¹ t.1,T.reverse B (g*h)⁻¹ t.2) =
      (fieldMotion p h⁻¹ (fieldMotion p g⁻¹ t.1),T.reverse B h⁻¹ (T.reverse B g⁻¹ t.2))
    rw [mul_inv_rev,T.reverse_mul,map_mul]
    rfl

theorem moving_head (g : N) (t : T.Space B) :
    ((T.moving B p).act g t).1 = fieldMotion p g⁻¹ t.1 := rfl

theorem moving_link (g : N) (t : T.Space B) (j : Fin k) :
    T.link (j := j) (g := g) rfl (((T.moving B p).act g t).2 (T.action.act j g)).val =
      (t.2 j).val := by
  have eq : T.reverse B g ((T.moving B p).act g t).2 = t.2 := by
    change T.reverse B g (T.reverse B g⁻¹ t.2) = t.2
    rw [← T.reverse_mul,mul_inv_cancel,T.reverse_one]
  exact congrArg (fun f : (∀ j, T.block B j) => (f j).val) eq

set_option synthInstance.maxHeartbeats 120000 in
theorem moving_smul (g : N) (r : K) (t : T.Space B) :
    (T.moving B p).act g (show T.Space B from r • t) =
      (show T.Space B from fieldMotion p g⁻¹ r • (T.moving B p).act g t) :=
  Prod.ext (map_mul (fieldMotion p g⁻¹) r t.1) (funext fun j =>
    Subtype.ext (T.link_semilinear p (j := j) (g := g⁻¹) rfl r _))

variable [IsSimpleRing (Corner i)]

def semilinear : Semi («K» := ↥K) (G := ↥N) (fieldMotion p) (T.Space B) where
  act g := ((T.moving B p).act g).toAddMonoidHom
  act_one := (T.moving B p).act_one
  act_mul := (T.moving B p).act_mul
  act_smul := T.moving_smul B p

theorem moving_eq_turn (fix : N ≤ fieldStab (vertex P R d).motion i) (g : N) (t : T.Space B) :
    (T.moving B p).act g t = (T.turn B fix).act g t := by
  obtain ⟨_,h⟩ := fix (g⁻¹).property
  exact Prod.ext (Subtype.ext (h _ t.1.property)) rfl

omit [IsSimpleRing (Corner i)] in
theorem moving_point (g : N) : (T.moving B p).act g (T.point B) = T.point B :=
  Prod.ext (map_one (fieldMotion p g⁻¹))
    (funext fun j => Subtype.ext (map_zero (T.link (g := g⁻¹) (j := j) rfl)))

end Fiber

end GI.Auxiliary.SingleExponential.Components.Synchronization.Arrows
