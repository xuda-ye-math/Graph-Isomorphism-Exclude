module

public import GIReduce.LogSquared.Coordinates.PlaneSchedule

@[expose] public section

/-! # Explicit natural coordinates and the prime-field projection -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Coordinates.Native

open GI.LogSquared.Classical GI.LogSquared.Classical.Natural GI.LogSquared.Classical.Twist.Data
open GI.LogSquared.Models GI.FiniteAlgebra Module
open Matrix GI.ClassicalGroup
open _root_.CFSG.Open GI.Simple.ClassicalBridge
open scoped MatrixGroups

namespace Readout


def start : Unit ≃ Fin 1 where
  toFun _ := 0
  invFun _ := ()
  left_inv _ := rfl
  right_inv _ := Subsingleton.elim _ _

def order : ∀ n, Ix n ≃ Fin (n+1)
  | 0 => start
  | n+1 =>
    (Equiv.sumCongr start (order n)).trans
      (finSumFinEquiv.trans (finCongr (by omega)))

def labels (n : ℕ) : Unit ⊕ Ix n ≃ Fin (n+2) := order (n+1)

open PowerCode
variable (p a : ℕ) [Fact p.Prime] [NeZero a]

def constant : Word p a →+ ZMod p where
  toFun x := x 0
  map_zero' := rfl
  map_add' _ _ := rfl

theorem normalized : constant p a (unitVector 0) = 1 := by
  change unitVector (p := p) (0 : Fin a) 0 = 1
  simp [unitVector]

end Readout

end GI.LogSquared.Coordinates.Native
end
