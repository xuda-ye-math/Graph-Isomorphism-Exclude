module

public import Isomorphism.SingleExponential.Auxiliary.Projection.Code

@[expose] public section

/-!
# Physical projection step and stable exit

A proper side reports the current opposite algebra. When both
tests pass, the two shifts and corrected records are written
together. At stability the sole remaining test is a cyclic transport.
-/

noncomputable section

namespace GI.RAM.Auxiliary.SingleExponential.ProjectionRAM

open GI.FiniteAlgebra GI.Position.Batches GI.Auxiliary.Projection Module MulOpposite
open GI.Auxiliary.SingleExponential.Projected
open Formula First First.Image GI.RAM.Quartic BasisRAM

namespace Test

variable {α β : Type} {Γ : Formula.Context α} {Δ : Formula.Context β} {q : α → Board}
    {S : ∀ i, (q i).StageAt} {e : ∀ i, IndexedBasis (q i).F (S i).E}
    {y : ∀ i, (q i).V} (h : Test Γ q S e y)
include h

theorem by_trial {w : α → Bits}
    (miss : ∀ {β : Type} (f : β → α),
      (∀ j, ∃ t, (q (f j)).trial (S (f j)) (e (f j)) (y (f j)) = Stage.Trial.proper t) →
      Word (Γ.reindex f) (fun j => w (f j)))
    (hit : ∀ {β : Type} (f : β → α)
      (u : ∀ j, (S (f j)).Passes (y (f j)) (q (f j)).l),
      (∀ j, (q (f j)).trial (S (f j)) (e (f j)) (y (f j)) = Stage.Trial.pass (u j)) →
      Word (Γ.reindex f) (fun j => w (f j))) :
    Word Γ w := by
  apply cases_word h.passed
  · let f := @Subtype.val α (fun i => (q i).passed (S i) (e i) (y i))
    have t : ∀ j, ∃ u, (q (f j)).trial (S (f j)) (e (f j)) (y (f j)) = Stage.Trial.pass u :=
      fun j => pass_exists (S := S (f j)) _ _ _ _ _ _ _ j.property
    choose u hu using t
    exact hit f u hu
  · exact miss _ (fun j => failure (S := S j.val) _ _ _ _ _ _ _ j.property)

theorem question :
    Word Γ (fun i => (q i).question (y i) (e i)) :=
  Double.join_word h.target h.other.coeff.images

end Test

namespace Live

variable {α β : Type} {Γ : Formula.Context α} {Δ : Formula.Context β} {q : α → Board}
    {R : ∀ i, (q i).Current} (h : Live Γ q R)
include h

theorem step : Word Γ (fun i => (q i).wire ((q i).step (R i))) := by
  apply h.left.by_trial
  · intro β f ht
    apply ((Word.const _ [true,false,true]).append (h.left.question.reindex f)).congr
    intro j
    obtain ⟨_,he⟩ := ht j
    exact ((q (f j)).left_exit _ he).symm
  intro β f u hu
  have a := h.reindex f
  apply a.right.by_trial
  · intro γ g ht
    apply ((Word.const _ [true,true,false]).append (a.right.question.reindex g)).congr
    intro j
    obtain ⟨_,he⟩ := ht j
    exact ((q (f (g j))).right_exit _ (hu (g j)) he).symm
  intro γ g v hv
  have hw := (a.reindex g).advance (fun j => u (g j)) v (fun j => hu (g j)) hv
  exact ((Word.bit _ false).append hw).congr fun j =>
    ((q (f (g j))).moving _ (hu (g j)) (hv j)).symm

theorem finish (hs : ∀ i, (R i).stage.Stable) :
    Word Γ (fun i => (q i).result ((R i).finish (q i).d (q i).b (q i).a.2 (hs i))) := by
  have hw := h.first.transport _ _ h.input.source h.parts.1
  apply by_unit (q := fun i => (q i).seek (R i)) hw
  · intro β f ht
    exact (Word.const _ [false,false]).congr fun j =>
      ((q (f j)).reject _ (hs (f j)) (ht j)).symm
  intro β f u hu hv
  have hm := (h.first.reindex f).includeValue (fun j => (u j).val) hv
  exact ((Word.const _ [true,true]).append (Double.join_word (h.state.reindex f) hm)).congr
    fun j => ((q (f j)).common _ (hs (f j)) (hu j)).symm

end Live

end GI.RAM.Auxiliary.SingleExponential.ProjectionRAM
