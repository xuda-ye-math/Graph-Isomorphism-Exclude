module

public import Isomorphism.LogSquared.CircuitRAM.Addresses
public import GIMachine.Quartic.Aligned.Common.Fields

@[expose] public section

/-! # Memory bounds for the straight-line evaluator on bounded group words -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 480000
set_option maxRecDepth 4500

namespace GI.LogSquared.StraightLine

open GI.Sift
open scoped _root_.Classical

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Atom
open GI.RAM.Quartic.Aligned.Common
open GI.RAM.First.Quartic.Inflation.Solvable.Multiplicative (Data Inversion)
namespace Evaluate

variable {H : Type} [Group H] (c : H → Bits) (s : List H) (p : List Instruction)

def registers (i : ℕ) := (p.take i).foldl advance (1 :: s)
def memory (i : ℕ) := GI.RAM.Quartic.Aligned.Common.fields ((registers s p i).map c)

theorem total (l : List H) (q : List Instruction) :
    (q.foldl advance l).length = l.length + q.length := by
  induction q generalizing l with
  | nil => simp
  | cons a q ih =>
    rw [List.foldl_cons,ih]
    simp only [advance,List.length_append,List.length_cons,List.length_nil]
    omega

theorem size (i : ℕ) (hi : i ≤ p.length) :
    (registers s p i).length = 1 + s.length + i := by
  rw [registers,total,List.length_cons,List.length_take,min_eq_left hi]
  omega

omit [Group H] in
theorem room (B : ℕ) (hb : ∀ x, (c x).length ≤ B) (l : List H) :
    (GI.RAM.Quartic.Aligned.Common.fields (l.map c)).length ≤ l.length * (2*B+1) := by
  induction l with
  | nil => simp [GI.RAM.Quartic.Aligned.Common.fields]
  | cons x l ih =>
    change (Driver.frame (c x) ++ GI.RAM.Quartic.Aligned.Common.fields (l.map c)).length ≤ _
    rw [List.length_append,Driver.frame_length,List.length_cons,Nat.succ_mul l.length]
    have := hb x
    omega

theorem usage (B : ℕ) (hb : ∀ x, (c x).length ≤ B) (i : ℕ) (hi : i ≤ p.length) :
    (memory c s p i).length ≤ (1 + s.length + p.length) * (2*B + 1) := by
  apply (room c B hb _).trans
  rw [size s p i hi]
  exact Nat.mul_le_mul_right _ (Nat.add_le_add_left hi _)

def value (l : List H) (q : Instruction) :=
  l.getD q.1 1 * l.getD q.2.1 1 * (l.getD q.2.2 1)⁻¹

theorem next (i : Fin p.length) :
    memory c s p (i.val+1) = memory c s p i.val ++
      Driver.frame (c (value (registers s p i.val) (p.get i))) := by
  rw [memory,registers,List.take_succ_eq_append_getElem i.isLt,List.foldl_append,
    List.foldl_cons,List.foldl_nil,advance,List.map_append,
    GI.RAM.Quartic.Aligned.Common.fields,List.flatMap_append]
  simp only [List.map_cons,List.map_nil,List.flatMap_cons,List.flatMap_nil,List.append_nil]
  rfl

end Evaluate

end GI.LogSquared.StraightLine
end
