module

public import GIE.Positions.Index
public import GIE.Positions.Numbers

@[expose] public section

/-! # The line read by the survey and the subgroup fixing its direction -/

noncomputable section
namespace GIE.Positions

set_option maxHeartbeats 950000
set_option maxRecDepth 4800
set_option exponentiation.threshold 4096
open GI GI.FiniteAlgebra GI.Vector.Coordinates Module
open GI.LogSquared.Wide.Wire.LeafPlay GI.Vector.Affine GI.Vector.Affine.Frame.Chief
attribute [local instance] GI.Vector.Affine.Frame.FourthPower.spaceGroup
  GI.Vector.Affine.Frame.FourthPower.spaceModule
open scoped Classical
variable (x : Root)

open GI.LogSquared.ShortDual GI.LogSquared.Coordinates.Native
open Alternating
open scoped Root

namespace Choice
variable (u : AlternatingRow)

abbrev form : Dual u.K u.X := u.dual.answer_spec.choose

theorem spec : u.dual.Correct u.dual.chosen (form u) := u.dual.answer_spec.choose_spec.1

def first : Fin u.dim := ⟨0,by
  have h := u.root.verified u.a
  exact lt_of_lt_of_le (by decide : 0 < 2) (h.positive.trans_eq h.width_eq.symm)⟩

def matrix : End u.K u.X := (form u).smulRight (u.axes (first u))

theorem nonzero : matrix u ≠ 0 := by
  intro h
  apply (spec u).2.1
  ext v
  have e : form u v • u.axes (first u) = 0 := LinearMap.congr_fun h v
  exact (smul_eq_zero.mp e).resolve_right (u.axes.ne_zero _)

abbrev mask : Finset (Fin u.model.count) := Cut.B u.dual.chosen

abbrev subgroup := (rotations u.original (mask u)).comap (u.root.chief.movingAut u.a)

theorem cost {r : ℕ} (cap : u.root.d ≤ 2^r) :
    (subgroup u).index ≤ u.root.width u.a ^ (32*r+1) := by
  have hv := u.model.seven
  have hj := Simple.alt_degree_le (show 3 ≤ u.model.count by omega)
    u.original (u.root.chief.moving_embeds u.a)
  have hi := (pull_index _ (u.root.chief.movingAut u.a)).trans
    (rotation_bound hv u.original (mask u))
  have price : 2^(mask u).card ≤ u.dual.dim^32 :=
    (congrArg (fun j : ℕ => 2^j) (show (mask u).card = u.dual.chosen.val from Cut.cardB _)).le.trans
      ((Nat.le_mul_of_pos_right _ (Nat.choose_pos (Nat.le_of_lt_succ u.dual.chosen.isLt))).trans (spec u).2.2.2.1)
  rw [u.dimension] at price
  exact hi.trans (chosen_bound (hj.trans cap)
    price
    (u.root.verified u.a).positive)

theorem proportional (g : u.root.chief.slotFix u.a) (hg : g ∈ subgroup u) :
    ∃ c : u.Kˣ, ∀ v, matrix u ((u.root.chief.fixedAction u.a).act g v) =
      (c : u.K) • matrix u v := by
  obtain ⟨t,ht,eq⟩ := Subgroup.mem_comap.mp hg
  have h : ∃ c : u.Kˣ, ∀ v, (u.root.chief.fixedAction u.a).act g v =
      (c : u.K) • (u.root.chief.movingAction u.a).act t v := by
    apply Normalized.inner_compare _ (u.root.chief.movingFull u.a)
    intro a
    have e := u.root.chief.fixedFactor u.a g a
    rw [map_inv,← eq,← map_inv,MulAut.conj_apply,inv_inv] at e
    exact e
  obtain ⟨c,hc⟩ := h
  obtain ⟨b,hb⟩ := (show Alternating.Line u.ρ (unused (mask u)) (form u) from (spec u).2.2.1) (u.original t) ht
  have hb' (v : u.X) : form u ((u.root.chief.movingAction u.a).act t v) = (b : u.K) • form u v := by
    have e := hb v
    change form u ((u.root.chief.movingAction u.a).act (u.original.symm (u.original t)) v) = _ at e
    rw [MulEquiv.symm_apply_apply] at e
    exact e
  refine ⟨c*b,fun v => ?_⟩
  rw [hc,map_smul,matrix,LinearMap.smulRight_apply,LinearMap.smulRight_apply,hb',
    Units.val_mul,mul_smul,smul_assoc]
end Choice

end GIE.Positions
