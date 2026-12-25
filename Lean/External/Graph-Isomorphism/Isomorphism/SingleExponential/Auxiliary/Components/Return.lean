module

public import GIReduce.Auxiliary.SingleExponential.Components.Nonfull
public import Isomorphism.SingleExponential.Auxiliary.Replay.Relay
public import GIMachine.Auxiliary.SingleExponential.Double.Site

@[expose] public section

/-!
# Returning a known non-full comparison

A failed entry can never yield a full verdict on its top subgroup.
The remaining two verdicts transmit an empty answer or a compressed
coset. Restoring this coset also works when the comparison is only a
necessary condition on the parent.
-/

noncomputable section
set_option autoImplicit false

namespace GI.RAM.Auxiliary.SingleExponential.Components

open GI.Auxiliary.Residue GI.Auxiliary.SingleExponential.Components
open GI.Auxiliary.SingleExponential.Recursion GI.Position.Batches Module

open Formula First First.Image GI.Faithful GI.RAM.Quartic GI.FiniteAlgebra
open Double
open GI.Auxiliary.SingleExponential.Forest
open scoped GI.RAM.Auxiliary.SingleExponential.Double.Job
open Adaptive First.Quartic.Inflation Affine.Mixed GI.Position.BudgetTest
open GI.FiniteAlgebra.Dispatch GI.FiniteAlgebra.Transport

namespace Return

variable {q : Instance} (x : Frame history q)

private theorem proper {l : List q.G} {r : q.G} (h : listGroup l < x.K) :
    RightSet (listGroup (compressWith q.D.test l)) r ≠ Set.univ := by
  rw [listGroup_compressWith q.D.correct]
  intro he
  apply h.not_ge
  intro g _
  have e : g*r ∈ RightSet (listGroup l) r := he.symm ▸ Set.mem_univ _
  simpa only [mem_rightSet,mul_inv_cancel_right] using e

def result (ht : x.K = ⊤) (hf : q.T ≠ Set.univ) (r : x.Restriction) : Nonfull q.T where
  answer := Relay.reply x r
  contains := by
    have target : q.T ⊆ x.solutions := fun g hg => ⟨hg,by
      rw [ht]
      exact Subgroup.mem_top _⟩
    cases r with
    | empty e => exact target.trans e.subset
    | full h => exact (hf (Set.eq_univ_of_forall fun g => h (ht.symm ▸ Subgroup.mem_top _))).elim
    | proper l z _ _ h =>
      change q.T ⊆ RightSet (listGroup (compressWith q.D.test l)) z
      rw [listGroup_compressWith q.D.correct]
      exact target.trans h
  proper := by
    cases r with
    | empty => exact Set.empty_ne_univ
    | full h => exact (hf (Set.eq_univ_of_forall fun g => h (ht.symm ▸ Subgroup.mem_top _))).elim
    | proper _ _ hs => exact proper x hs

theorem encoded (r : Nonfull (current x)) :
    let s := Solvable.reply (action q)
      (shorten q.D.test (Result.shift x.K.subtype x.z r.answer))
    (if bit (r.answer = none) = 1 then Codec.nat.put 0 ++ s else Codec.nat.put 1 ++ s) =
      Relay.wire x (returnTo x r) := by
  obtain ⟨a,h,hf⟩ := r
  cases a with
  | none =>
    dsimp only
    rw [ite_eq_left (bit_true rfl)]
    rfl
  | some b =>
    dsimp only
    rw [ite_eq_right (mt (bit_eq _).mp (Option.some_ne_none _))]
    rfl

variable {α : Type} {Γ : Context α} {p : α → Instance}
    (y : ∀ i, Frame history (p i))

theorem restore (r : ∀ i, Nonfull (current (y i)))
    (hs : Num Γ (fun i => (p i).degree))
    (hx : Word Γ (fun i => Solvable.reply (action (p i)) (some ⟨(y i).l,(y i).z⟩)))
    (hr : Word Γ (fun i => Solvable.reply ((action (p i)).comp (y i).K.subtype) (r i).answer)) :
    Word Γ (fun i => Relay.wire (y i) (returnTo (y i) (r i))) := by
  let u := fun i => action (p i)
  let f := fun i => (y i).K.subtype
  let a := fun i => (r i).answer
  have absent := Solvable.absent (fun i => (u i).comp (f i)) a hr
  have shift := Solvable.shift u f (fun i => (y i).z) a hs
    (Solvable.parts u (fun i => some ⟨(y i).l,(y i).z⟩) hs hx).2 hr
  have short := ScanRAM.shorten u (fun i => faithful (p i)) hs
    (fun i => (p i).D.test) (fun i => (p i).D.correct)
    (fun i => Result.shift (f i) (y i).z (a i)) shift
  exact (Word.iteEq absent (Num.const Γ 1) (Replay.tag 0 short) (Replay.tag 1 short)).congr
    (fun i => encoded (y i) (r i))

end Return
end GI.RAM.Auxiliary.SingleExponential.Components
