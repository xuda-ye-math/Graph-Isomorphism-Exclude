module

public import Isomorphism.SingleExponential.Auxiliary.Radical.Level
public import Isomorphism.SingleExponential.Auxiliary.Radical.Solved
public import Isomorphism.SingleExponential.Auxiliary.Basis.Match

@[expose] public section

/-!
# Adjusting the target and computing matched lifts

At the identity the original target determines the adjustment.
Matched motions at arbitrary labels use the same quotient and
the identity as target. Both computations retain the two original
coefficient bases throughout the diagonal test.
-/

noncomputable section

namespace GI.RAM.Auxiliary.SingleExponential.HistoryRAM

open Formula First First.Image GI.RAM.Quartic GI.FiniteAlgebra GI.Position.Batches Module MulOpposite
open GI.Auxiliary.Projection GI.Auxiliary.Common GI.Auxiliary.Common.Regular BasisRAM
open GI.Auxiliary.Residue GI.Auxiliary.Radical

open GI.Auxiliary.SingleExponential.Layers

namespace Equation

variable (k : Equation) (r : k.Ready) (j : ℕ) (good : k.claim r (j+1))

abbrev levelBasis := (Layer.System.currentBasis (L := k.stage r j) k.d (k.current r)).2
abbrev originAt := origin (k.leftFamily r) (k.rightFamily r) (k.targetUnit r)
  k.d (k.current r) (k.firstBasis r) (k.secondBasis r) j good
abbrev motion (x : k.G × k.H) := (k.matched r j good).choose x

theorem solved_origin :
    (k.leftFamily r).solve (k.rightFamily r) (k.targetUnit r) (k.stage r j).before 1
      k.d (k.levelBasis r j) (k.firstBasis r) (k.secondBasis r) =
      some ((k.originAt r j good).left,(k.originAt r j good).right) :=
  Level.solved_origin (k.leftFamily r) (k.rightFamily r) (k.targetUnit r) k.d
    (k.current r) (k.firstBasis r) (k.secondBasis r) j good

theorem solved_motion (x : k.G × k.H) :
    (k.leftFamily r).solve (k.rightFamily r) 1 (k.stage r j).before x
      k.d (k.levelBasis r j) (k.firstBasis r) (k.secondBasis r) =
      some ((k.stage r j).P (k.motion r j good x),(k.stage r j).B (k.motion r j good x)) :=
  Level.solved_motion (k.leftFamily r) (k.rightFamily r) (k.targetUnit r) k.d
    (k.current r) (k.firstBasis r) (k.secondBasis r) j good x

end Equation

namespace RecordView

variable {α β : Type} {Γ : Formula.Context α} {Δ : Formula.Context β}
    {k : α → Equation} {r : ∀ i, (k i).Ready} (h : RecordView Γ k r)
include h

variable {j : α → ℕ} (hj : Num Γ j) (good : ∀ i, (k i).claim (r i) (j i+1))
include hj

theorem solved (u : ∀ i, (r i).1ˣ) (x : ∀ i, (k i).G × (k i).H)
    (hu : Word Γ (fun i => vector ((k i).current (r i)) (u i).val))
    (hx : Word Γ (fun i => vector (k i).left.op ((k i).A.action (x i).1).val))
    (hy : Word Γ (fun i => vector (k i).right.op ((k i).B.action (x i).2).val))
    (v w : ∀ i, (r i).1ˣ)
    (he : ∀ i, ((k i).leftFamily (r i)).solve ((k i).rightFamily (r i)) (u i)
      ((k i).stage (r i) (j i)).before (x i) (k i).d ((k i).levelBasis (r i) (j i))
      ((k i).firstBasis (r i)) ((k i).secondBasis (r i)) = some (v i,w i)) :
    Word Γ (fun i => vector ((k i).current (r i)) (v i).val) ∧
      Word Γ (fun i => vector ((k i).current (r i)) (w i).val) :=
  Graph.correct (π := fun i => ((k i).stage (r i) (j i)).before)
    (E := fun i => (k i).leftFamily (r i)) (B := fun i => (k i).rightFamily (r i))
    h.current (h.quotient hj) (h.before hj) h.first h.second u x hu
    (h.liftLeft _ hx) (h.liftRight _ hy) (fun i => (v i,w i)) he

theorem origins : Word Γ (fun i => vector ((k i).current (r i))
    ((k i).originAt (r i) (j i) (good i)).left.val) ∧
    Word Γ (fun i => vector ((k i).current (r i))
    ((k i).originAt (r i) (j i) (good i)).right.val) :=
  h.solved hj (fun i => (k i).targetUnit (r i)) (fun _ => 1)
    h.target h.atLeft.identity h.atRight.identity
    (fun i => ((k i).originAt (r i) (j i) (good i)).left)
    (fun i => ((k i).originAt (r i) (j i) (good i)).right)
    (fun i => (k i).solved_origin (r i) (j i) (good i))

theorem originLeft : Word Γ (fun i => vector ((k i).current (r i))
    ((k i).originAt (r i) (j i) (good i)).left.val) :=
  (h.origins hj good).1

theorem originResidue : Word Γ (fun i => vector ((k i).residueBasis (r i)).2
    ((k i).reduction (r i) ((k i).originAt (r i) (j i) (good i)).left.val)) :=
  h.residue.apply _ (h.originLeft hj good)

theorem matched (x : ∀ i, (k i).G × (k i).H)
    (hx : Word Γ (fun i => vector (k i).left.op ((k i).A.action (x i).1).val))
    (hy : Word Γ (fun i => vector (k i).right.op ((k i).B.action (x i).2).val)) :
    Word Γ (fun i => vector ((k i).current (r i))
      (((k i).stage (r i) (j i)).P ((k i).motion (r i) (j i) (good i) (x i))).val) ∧
    Word Γ (fun i => vector ((k i).current (r i))
      (((k i).stage (r i) (j i)).B ((k i).motion (r i) (j i) (good i) (x i))).val) :=
  h.solved hj (fun _ => 1) x h.current.one hx hy
    (fun i => ((k i).stage (r i) (j i)).P ((k i).motion (r i) (j i) (good i) (x i)))
    (fun i => ((k i).stage (r i) (j i)).B ((k i).motion (r i) (j i) (good i) (x i)))
    (fun i => (k i).solved_motion (r i) (j i) (good i) (x i))

end RecordView

end GI.RAM.Auxiliary.SingleExponential.HistoryRAM
