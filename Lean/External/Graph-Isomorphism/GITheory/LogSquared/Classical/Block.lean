module

public import GITheory.LogSquared.Classical.Natural

@[expose] public section

/-!
# The column radical of a covector stabilizer

Use the distinguished coordinate on the left. Then the stabilizer
of its coordinate functional has first row (1, 0), and multiplication
on the lower blocks is the usual affine product.
-/

namespace GI.LogSquared.Classical.Natural
open Matrix Multiplicative

variable {F ι : Type*} [Field F] [Fintype ι] [DecidableEq ι]

def block (v : ι → F) (a : SpecialLinearGroup ι F) : SpecialLinearGroup (Unit ⊕ ι) F :=
  ⟨fromBlocks 1 0 (of fun i _ => v i) a.val,by rw [det_fromBlocks_zero₁₂,det_one,a.property,one_mul]⟩

theorem block_mul (v w : ι → F) (a b : SpecialLinearGroup ι F) :
    block v a * block w b = block (v + a • w) (a*b) := by
  apply Subtype.ext
  change (fromBlocks (1 : Matrix Unit Unit F) 0 (of fun i _ => v i) a.val) *
    fromBlocks 1 0 (of fun i _ => w i) b.val =
      fromBlocks 1 0 (of fun i _ => (v + a • w) i) (a.val*b.val)
  rw [fromBlocks_multiply]
  simp only [Matrix.mul_one,Matrix.zero_mul,Matrix.mul_zero,add_zero,zero_add]
  congr 1

@[simp] theorem block_one : block (0 : ι → F) 1 = 1 :=
  Subtype.ext fromBlocks_one

def radical : Multiplicative (ι → F) →* SpecialLinearGroup (Unit ⊕ ι) F :=
  MonoidHom.mk' (fun u => block (toAdd u) 1) (by
    intro u v
    rw [block_mul,one_smul,one_mul]
    rfl)

def levi : SpecialLinearGroup ι F →* SpecialLinearGroup (Unit ⊕ ι) F :=
  MonoidHom.mk' (block 0) (by intro a b; rw [block_mul,smul_zero,zero_add])

theorem commute (a : SpecialLinearGroup ι F) (v : ι → F) :
    radical (ofAdd (a • v)) * levi a = levi a * radical (ofAdd v) := by
  change block (a • v) 1 * block 0 a = block 0 a * block v 1
  rw [block_mul,block_mul,one_smul,add_zero,zero_add,one_mul,mul_one]

theorem factor (v : ι → F) (a : SpecialLinearGroup ι F) :
    block v a = radical (ofAdd v) * levi a := by
  change _ = block v 1 * block 0 a
  rw [block_mul,one_smul,add_zero,one_mul]

end GI.LogSquared.Classical.Natural
