module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Linear.Dispatch.Carries
public import GIMachine.Quartic.Affine.Nonunit.Find

@[expose] public section

/-!
# First nonzero carrier and multiplicative preimage

The selected operator is exactly the first nonzero kernel row.
The unit encoding stores its value. The inverse constructed by the
semantic linear solve is only used to verify invertibility.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.LinearRAM

open Formula Image GI.RAM.Quartic
open GI.RAM.Quartic.Aligned.Common
open GI.FiniteAlgebra.Transport

open GI.FiniteAlgebra
open Solvable.Scalar (chart encode)
open scoped IsMulCommutative

namespace Powers

variable {α : Type} {Γ : Formula.Context α}

abbrev exponent (B : Solvable.Frame) (r : List B.N.V) :=
  (FiniteAlgebra.echelon (carrying B r r) (chart B).tests).length

def nonzero (B : Solvable.Frame) (x : B.N.action.operators) :=
  let _ := (chart B).decEq
  decide (x ≠ 0)

section

variable (B : Solvable.Frame) (xs : List B.N.action.operators)
    [B.N.action.Scalar]

def fetch (k : ℕ) :=
  let _ := (chart B).decEq
  match B.N.action.pickUnit (chart B) xs with
  | none => none
  | some b => B.N.action.pullPower B.N.π B.N.points B.N.gens b (B.p ^ k - 1)

theorem miss (k : ℕ) (he : xs.find? (nonzero B) = none) : fetch B xs k = none := by
  let _ := (chart B).decEq
  have hp : B.N.action.pickUnit (chart B) xs = none := by
    unfold LinearRight.pickUnit
    split
    · rfl
    · rename_i x hx
      cases he.symm.trans hx
  unfold fetch
  dsimp only
  rw [hp]

theorem hit (k : ℕ) (x : B.N.action.operators) (he : xs.find? (nonzero B) = some x) :
    let _ := (chart B).decEq
    fetch B xs k = B.N.action.pullPower B.N.π B.N.points B.N.gens
      (B.N.action.makeUnit (chart B) x
        (of_decide_eq_true (List.find?_some (p := fun y => decide (y ≠ 0)) he))) (B.p ^ k - 1) := by
  let _ := (chart B).decEq
  have hn : x ≠ 0 := of_decide_eq_true (List.find?_some (p := fun y => decide (y ≠ 0)) he)
  have hp : B.N.action.pickUnit (chart B) xs =
      some (B.N.action.makeUnit (chart B) x hn) := by
    unfold LinearRight.pickUnit
    split
    · rename_i hx
      cases he.symm.trans hx
    · rename_i y hy
      obtain rfl := Option.some.inj (he.symm.trans hy)
      rfl
  unfold fetch
  dsimp only
  rw [hp]

end

variable {F : α → Solvable.Frame} (h : Solvable.Data Γ F)

include h

theorem dimension (r : ∀ i, List (F i).N.V)
    (hr : Word Γ (fun i => (F i).rows (r i))) :
    Num Γ (fun i => exponent (F i) (r i)) :=
  Elimination.rank (fun i => (chart (F i)).tests)
    (fun i => carrying (F i) (r i) (r i)) h.prime h.opWidth (carry h r r hr hr)

theorem search (xs : ∀ i, List (F i).N.action.operators)
    (hx : Word Γ (fun i => Elimination.rows (chart (F i)).tests (xs i))) :
    Word Γ (fun i => Elimination.result (chart (F i)).tests
      ((xs i).find? (nonzero (F i)))) := by
  let n := fun i => (xs i).length
  have test := Nonunit.is_zero (Γ := Γ.bindFin n)
    (p := fun z => (F z.1).p) (V := fun z => (F z.1).N.action.operators)
    (fun z => chart (F z.1)) (fun z => (xs z.1).get z.2)
    (Elimination.all_rows (p := fun i => (F i).p) (V := fun i => (F i).N.action.operators)
      (cs := fun i => (chart (F i)).tests) (xs := xs) h.opWidth hx)
  apply Nonunit.findRow xs (fun i => nonzero (F i)) h.opWidth hx
  apply (bit_not test).congr
  intro z
  simp only [nonzero,decide_eq_true_eq]

theorem fetch_word [∀ i, (F i).N.action.Scalar]
    (xs : ∀ i, List (F i).N.action.operators)
    (hx : Word Γ (fun i => Elimination.rows (chart (F i)).tests (xs i)))
    {k : α → ℕ} (hk : Num Γ k) :
    Word Γ (fun i => Solvable.reply (F i).act (fetch (F i) (xs i) (k i))) := by
  apply Nonunit.by_result (fun i => (xs i).find? (nonzero (F i))) (search h xs hx)
  · intro β e no
    apply (Word.bit _ false).congr
    intro b
    rw [miss _ _ _ (no b)]
    rfl
  · intro β e x someX data
    let de : ∀ b, DecidableEq (F (e b)).N.action.operators :=
      fun b => (chart (F (e b))).decEq
    let u := fun b => (F (e b)).N.action.makeUnit (chart (F (e b))) (x b)
      (of_decide_eq_true (List.find?_some (p := fun y => decide (y ≠ 0)) (someX b)))
    apply (pull (h.reindex e) (hk.reindex e) u data).congr
    intro b
    exact congrArg (Solvable.reply (F (e b)).act) (hit _ _ _ _ (someX b)).symm

end Powers

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.LinearRAM
