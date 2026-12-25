module

public import Isomorphism.LogSquared.CircuitRAM.Natural
public import GIMachine.Quartic.Binary.Group

@[expose] public section

/-! # Decoding the three unary fields of every gate -/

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

theorem address_fields (p : List Instruction) (i : Fin p.length) :
    let w := p.flatMap formatGate.put
    field w (3*i.val) = (p.get i).1 ∧
    field w (3*i.val+1) = (p.get i).2.1 ∧
    field w (3*i.val+2) = (p.get i).2.2 := by
  induction p with
  | nil => exact Fin.elim0 i
  | cons q p ih =>
    have e : (q :: p).flatMap formatGate.put = Codec.nat.put q.1 ++
        (Codec.nat.put q.2.1 ++ (Codec.nat.put q.2.2 ++ p.flatMap formatGate.put)) := by
      simp only [List.flatMap_cons,formatGate,Codec.pair,List.append_assoc]
    dsimp only
    rw [e]
    cases i using Fin.cases with
    | zero => simp
    | succ i =>
      simp only [Fin.val_succ,Nat.mul_succ,field_succ]
      exact ih i

variable {α : Type} {Γ : Context α} {p : α → List Instruction}

theorem addresses (h : Word Γ (fun a => formatGate.list.put (p a)))
    (i : ∀ a, Fin (p a).length) (hi : Num Γ (fun a => (i a).val)) :
    Num Γ (fun a => ((p a).get (i a)).1) ∧
    Num Γ (fun a => ((p a).get (i a)).2.1) ∧
    Num Γ (fun a => ((p a).get (i a)).2.2) := by
  have w : Word Γ (fun a => (p a).flatMap formatGate.put) :=
    (Labels.readNat (n := fun a => (p a).length) (x := fun a =>
      (p a).flatMap formatGate.put) h).2
  have k := (Num.const _ 3).mul hi
  exact ⟨(w.field k).congr (fun a => (address_fields _ (i a)).1),
    (w.field (k.add (Num.const _ 1))).congr (fun a => (address_fields _ (i a)).2.1),
    (w.field (k.add (Num.const _ 2))).congr (fun a => (address_fields _ (i a)).2.2)⟩

end Evaluate

end GI.LogSquared.StraightLine
end
