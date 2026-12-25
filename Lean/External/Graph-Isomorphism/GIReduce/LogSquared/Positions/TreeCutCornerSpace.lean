module

public import GIReduce.LogSquared.Positions.TreeCutCornerPivot

@[expose] public section

/-!
# The row multiplicity space is the image of a primitive idempotent
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Cut
open Module GI.FiniteAlgebra MulOpposite
variable {A F : Type} [Ring A] [Field F]
variable {J : Type} [DecidableEq J] (b : J → RingFrame F)
variable (s : ∀ i, Pivot (b i)) (i : J)
variable (Y : Type) [AddCommGroup Y] [Module (frameRing b) Y]

def pinSpace : AddSubgroup Y where
  carrier := {y | pin b s i 1 • y = y}
  zero_mem' := smul_zero _
  add_mem' := by
    intro x y hx hy
    exact (smul_add _ x y).trans (congrArg₂ (· + ·) hx hy)
  neg_mem' := by
    intro x hx
    exact (smul_neg _ x).trans (congrArg Neg.neg hx)

@[instance_reducible]
def pinScalar : SMul (b i).E (pinSpace b s i Y) where
  smul r y := ⟨pin b s i r • y.val,by
    change pin b s i 1 • pin b s i r • y.val = _
    rw [← mul_smul,pin_mul,one_mul]⟩

attribute [instance] pinScalar

@[instance_reducible]
def pinModule : Module (b i).E (pinSpace b s i Y) :=
  Module.ofMinimalAxioms
    (fun r x y => Subtype.ext (smul_add (pin b s i r) x.val y.val))
    (fun r t x => Subtype.ext (show pin b s i (r+t) • x.val = _ by rw [pin_add,add_smul]; rfl))
    (fun r t x => Subtype.ext (show pin b s i (r*t) • x.val = _ by rw [← pin_mul,mul_smul]; rfl))
    (fun x => Subtype.ext x.property)

attribute [instance] pinModule

def columnRow (y : Y) : cols (b i) →ₗ[(b i).E] pinSpace b s i Y where
  toFun x := ⟨atom b i x (s i).t • y,by
    change pin b s i 1 • atom b i x (s i).t • y = _
    rw [← mul_smul,pin_atom,one_smul]⟩
  map_add' x z := by
    apply Subtype.ext
    change atom b i (x+z) (s i).t • y = _
    rw [atom_add,add_smul]
    rfl
  map_smul' r x := by
    apply Subtype.ext
    change atom b i (r • x) (s i).t • y = pin b s i r • atom b i x (s i).t • y
    rw [← mul_smul,pin_atom]

end Cut

end Mixed
end GI.LogSquared.Positions
end

