module

public import GIReduce.LogSquared.Tables.Support

@[expose] public section

/-!
# The unmarked block of a frame in its original coordinates
-/

set_option autoImplicit false
namespace GI.LogSquared.Star.Linear
open Matrix GI.Tables
open scoped MatrixGroups

variable {F : Type} [Field F] {a b n r B : ℕ}

open GI.LogSquared.Models GI.Height.OuterBudget.Projective
variable {m : ℕ}

open GI.LogSquared.Dense
variable {l k : ℕ}

def trailing (F : Type) [Field F] (e : Space a b ≃ Fin m) : Block F m b where
  put := Matrix.of fun i j => if i = e (.inr j) then 1 else 0
  get := Matrix.of fun j i => if i = e (.inr j) then 1 else 0
  split := by
    ext i j
    simp [Matrix.mul_apply,Matrix.one_apply,eq_comm]

theorem trailing_val (e : Space a b ≃ Fin m) (g : SL(b,F)) :
    (SpecialLinearGroup.reindex F e (pad a g)).val = extend (trailing F e) g.val := by
  change Matrix.reindex e e (pad a g).val = _
  ext i j
  obtain ⟨s,rfl⟩ := e.surjective i
  obtain ⟨t,rfl⟩ := e.surjective j
  cases s <;> cases t <;>
    simp [pad_val,Matrix.reindex_apply,extend,trailing,Matrix.mul_apply,Matrix.one_apply]

theorem dual_pad (g : SL(b,F)) :
    opposite F a b (pad a g) = pad a (GI.Height.OuterBudget.Projective.dual g) := by
  apply Subtype.ext
  change ((pad a g)⁻¹).valᵀ = _
  rw [← map_inv,pad_val,pad_val]
  ext (i|i) (j|j) <;> simp [Matrix.one_apply,eq_comm]
  rfl

namespace Frame
variable (z : Frame F m)

def surviving : Block F m z.rest := move z.2.2 (trailing F z.indices)

def orient : MulAut SL(z.rest,F) :=
  if z.2.1 then graphSpecial else MulEquiv.refl _

theorem rewind (g : SL(z.rest,F)) :
    z.change (pad z.left (z.orient g)) = basisChange z.indices z.2.2 (pad z.left g) := by
  unfold change orient
  split
  · change basisChange z.indices z.2.2 (opposite F _ _ (pad _ (GI.Height.OuterBudget.Projective.dual g))) = _
    rw [dual_pad,dual_twice]
  rfl

theorem surviving_val (g : SL(z.rest,F)) :
    (z.change (pad z.left (z.orient g))).val = extend z.surviving g.val := by
  rw [rewind]
  change (glSpecial _ (SpecialLinearGroup.reindex _ _ _)).val = _
  rw [glSpecial_val,trailing_val,move_val]
  rfl

end Frame
end GI.LogSquared.Star.Linear
