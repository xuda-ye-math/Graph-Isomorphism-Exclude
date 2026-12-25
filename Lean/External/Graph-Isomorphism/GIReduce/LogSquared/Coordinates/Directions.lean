module

public import GIReduce.LogSquared.Coordinates.RoundStep

@[expose] public section

/-! # Enumerate every translation direction once by its ordered tuple -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Coordinates.Native

open GI.LogSquared.Classical GI.LogSquared.Classical.Natural
open GI.LogSquared.Coordinates.Native.Readout
open Matrix Module Multiplicative
open scoped MatrixGroups

namespace Descent

variable {F K V : Type} [Field F] [Field K] [AddCommGroup V] [Module K V]
    {n m j t : ℕ}

open GI.LogSquared.Classical.Twist.Data GI.LogSquared.Models
variable {p : ℕ} [Fact p.Prime] [Fintype F] [Algebra (ZMod p) F]

def primeIndex (p : ℕ) [Fact p.Prime] : Fin p ≃ ZMod p where
  toFun j := j.val
  invFun j := ⟨j.val,ZMod.val_lt j⟩
  left_inv j := Fin.ext (ZMod.val_natCast_of_lt j.isLt)
  right_inv _ := ZMod.natCast_zmod_val _

def directions (w : CoverTable F) (m : ℕ) := tuples w.rows (m+2)

def toTail (m : ℕ) (v : Fin (m+2) → F) : Unit ⊕ Ix m → F := v ∘ labels m

omit [Field F] [Fintype F] in
theorem flat_tail (m : ℕ) (v : Fin (m+2) → F) :
    flat (m := m+1) (toTail m v) = v := by
  funext j
  exact congrArg v ((order (m+1)).apply_symm_apply j)

def directionIndex (w : CoverTable F) (m : ℕ) :
    Fin (directions w m).length ≃ (Unit ⊕ Ix m → F) :=
  Equiv.ofBijective (fun j => toTail m ((directions w m).get j)) (by
    apply (Fintype.bijective_iff_surjective_and_card _).mpr
    constructor
    · intro v
      obtain ⟨j,h⟩ := List.mem_iff_get.mp (tuples_all w.all (m+2) (v ∘ (labels m).symm))
      refine ⟨j,?_⟩
      change toTail m ((tuples w.rows (m+2)).get j) = v
      rw [h]
      ext i
      simp [toTail]
    · rw [Fintype.card_fin,directions,tuples_size,w.length,Nat.card_eq_fintype_card,
        Fintype.card_fun,Fintype.card_sum,Fintype.card_unit,ix_card]
      congr 1
      omega)

end Descent

end GI.LogSquared.Coordinates.Native
end
