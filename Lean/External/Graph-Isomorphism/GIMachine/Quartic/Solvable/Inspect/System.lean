module

public import GIMachine.Quartic.Solvable.Inspect.Pieces
public import GIMachine.Quartic.Solvable.Blocks.Interface

@[expose] public section

/-!
# The numbered system of primitive summands of a normal algebra

Number each label by its position in the deterministic Frobenius
enumeration. The orbit and block selector uses this enumeration,
including its first element and its transitivity test.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Solvable.Frame

open GI.FiniteAlgebra GI.FiniteAlgebra.Solvable
open scoped IsMulCommutative

variable (F : Frame) (hn : 0 < F.N.dimension) (s : List F.N.G)
    [(listGroup s).Normal] (ha : F.N.action.Commuting (listGroup s))

theorem inspect_nil
    (h : letI := F.N.algebra_commutes ha; ¬ reducedTest (F.N.algebraData s)) :
    F.inspectBits (F.inspect hn s ha) =
      (letI := F.N.algebra_commutes ha
       true :: (Codec.nat.put 0 ++ F.rows (commonRows F.N.coords (F.N.algebraData s)))) := by
  let := F.N.algebra_commutes ha
  unfold inspect Dispatch.Frame.inspectWith
  dsimp only
  rw [dite_eq_right h]
  rfl

variable [IsMulCommutative (F.restrict s).ops]

def system [hf : Finite (F.restrict s).ops] [DecidableEq (F.restrict s).ops]
    [IsReduced (F.restrict s).ops] [ht : Fintype (Label (F.restrict s).ops)]
    [hnt : Nontrivial (Label (F.restrict s).ops)] : Blocks.Labels :=
  let eq : DecidableEq (Label (F.restrict s).ops) := inferInstance
  let xs := (F.restrict s).pieces
  let hn := GI.RAM.Quartic.Inspect.distinct (F.restrict s).opData
  let hx := labels_full (F.restrict s).opData
  let e := Atom.View.number xs hn hx
  { F := F
    B := (F.restrict s).ops
    finite := hf
    fin := ht
    eq := eq
    nontrivial := hnt
    stable := F.N.algebra_normal (listGroup s)
    xs := xs
    full := hx
    k := Fintype.card (Label (F.restrict s).ops)
    e := e
    order := Atom.View.number_order xs hn hx }

theorem inspect_single
    (h : reducedTest (F.restrict s).opData)
    (hm : letI := (F.restrict s).opData.decEq
          letI := (F.restrict s).N.finite_operators
          letI := (reducedTest_iff (F.restrict s).opData).mp h
          letI := labelType (F.restrict s).opData
          Fintype.card (Label (F.restrict s).ops) ≤ 1) :
    F.inspectBits (F.inspect hn s ha) = [false] := by
  unfold inspect Dispatch.Frame.inspectWith
  dsimp only
  erw [dite_eq_left h,dite_eq_left hm]
  rfl

theorem inspect_many (h : reducedTest (F.restrict s).opData) :
    letI := (F.restrict s).opData.decEq
    letI := (F.restrict s).N.finite_operators
    letI := (reducedTest_iff (F.restrict s).opData).mp h
    letI := labelType (F.restrict s).opData
    ∀ hm : 1 < Fintype.card (Label (F.restrict s).ops),
      letI := Fintype.one_lt_card_iff_nontrivial.mp hm
      F.inspectBits (F.inspect hn s ha) = true :: F.decision (F.system s).choice := by
  intro hm
  unfold inspect Dispatch.Frame.inspectWith
  dsimp only
  erw [dite_eq_left h,dite_eq_right (not_le_of_gt hm)]
  unfold Blocks.Labels.choice
  split <;> split <;> first | rfl | contradiction

end GI.RAM.First.Quartic.Inflation.Solvable.Frame
