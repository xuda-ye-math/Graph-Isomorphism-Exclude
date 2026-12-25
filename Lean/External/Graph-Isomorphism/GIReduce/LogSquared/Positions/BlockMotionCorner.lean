module

public import GIReduce.LogSquared.Positions.BlockMotionUnits

@[expose] public section

/-!
# The multiplicity space at each matrix factor
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Blocks
namespace Motion

variable {I : Type} (K : I → Type) [∀ i, Field (K i)] (d : I → ℕ) [DecidableEq I]
    [∀ i, NeZero (d i)] (Z : Type) [AddCommGroup Z] [Module (ProductRing K d) Z]
    (i : I)

def corner : AddSubgroup Z where
  carrier := {z | cell K d i 0 0 1 • z = z}
  zero_mem' := smul_zero _
  add_mem' := fun {x y} hx hy => (smul_add _ x y).trans (congrArg₂ (· + ·) hx hy)
  neg_mem' := fun {x} hx => (smul_neg _ x).trans (congrArg Neg.neg hx)

@[instance_reducible]
def cornerScalar : SMul (K i) (corner K d Z i) where
  smul a z := ⟨cell K d i 0 0 a • z.val,by
    change cell K d i 0 0 1 • cell K d i 0 0 a • z.val = _
    rw [← mul_smul,cell_mul,one_mul]⟩

attribute [instance] cornerScalar

@[instance_reducible]
def cornerModule : Module (K i) (corner K d Z i) :=
  Module.ofMinimalAxioms
    (fun a x y => Subtype.ext (smul_add (cell K d i 0 0 a) x.val y.val))
    (fun a b x => Subtype.ext (show cell K d i 0 0 (a+b) • x.val = _ by
      rw [cell_add,add_smul]; rfl))
    (fun a b x => Subtype.ext (show cell K d i 0 0 (a*b) • x.val = _ by
      rw [← cell_mul K d i 0 0 0,mul_smul]; rfl))
    (fun x => Subtype.ext x.property)

attribute [instance] cornerModule

def pick (t : Fin (d i)) : Z →+ corner K d Z i where
  toFun z := ⟨cell K d i 0 t 1 • z,by
    change cell K d i 0 0 1 • cell K d i 0 t 1 • z = _
    rw [← mul_smul,cell_mul,one_mul]⟩
  map_zero' := Subtype.ext (smul_zero _)
  map_add' x y := Subtype.ext (smul_add _ x y)

abbrev Columns := ∀ j, Fin (d j) → corner K d Z j

def unpack : Z →+ Columns K d Z where
  toFun z j t := pick K d Z j t z
  map_zero' := funext fun _ => funext fun _ => map_zero _
  map_add' _ _ := funext fun _ => funext fun _ => map_add _ _ _

end Motion
end Blocks

end Mixed
end GI.LogSquared.Positions
end

