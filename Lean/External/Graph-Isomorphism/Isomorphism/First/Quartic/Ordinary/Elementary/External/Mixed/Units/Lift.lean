module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Units.Quotient

@[expose] public section

/-!
# Recovering an intertwiner from the quotient result

Only successful quotient calls enter the adjustment formula. In the
failure case the first bit already encodes the full answer.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.UnitRAM

open Formula Image GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.RAM.Quartic.Aligned.Common

namespace Ready

variable {α : Type} {Γ : Formula.Context α} {s : α → Stage}
    (h : Ready Γ s) (one : Word Γ (fun i => (s i).row 1))
include h one

theorem adjust (e f u : ∀ i, (s i).B)
    (he : Word Γ (fun i => (s i).row (e i))) (hf : Word Γ (fun i => (s i).row (f i)))
    (hu : Word Γ (fun i => (s i).row (u i))) :
    Word Γ (fun i => (s i).row (Cut.adjust (e i) (f i) (u i))) := by
  have a := h.mul _ e (h.mul f u hf hu) he
  have b := h.mul _ u (h.sub (fun _ => 1) f one hf) hu
  exact h.add _ _ a (h.mul _ _ b (h.sub (fun _ => 1) e one he))

theorem liftDecision (r : ∀ i, Reduction (s i))
    (hrs : Word Γ (fun i => (s i).rows (r i).xs)) (e f : ∀ i, (s i).B)
    (he : Word Γ (fun i => (s i).row (e i))) (hf : Word Γ (fun i => (s i).row (f i))) :
    Word Γ (fun i => (s i).answer
      (Cut.liftDecision (s i).c (r i).xs (r i).span (e i) (f i))) := by
  let q := fun i => (r i).quotient
  let z := fun i => Cut.decideConjugacy (q i).c ((r i).project (e i)) ((r i).project (f i))
  have a := (h.quotient r hrs).decide _ _ (h.project r hrs e he) (h.project r hrs f hf)
  let lift := fun i w => Cut.adjust (e i) (f i) ((r i).repr w)
  change Word Γ (fun i => (s i).answer ((z i).map (lift i)))
  apply Nonunit.by_result (cs := fun i => (q i).c.tests) z a
  · intro β k hk
    apply (Word.bit _ false).congr
    intro j
    rw [hk]
    rfl
  · intro β k w hk hw
    have hu := hw.congr (fun j => (r (k j)).row_repr (w j))
    have ha := (h.reindex k).adjust (one.reindex k) (fun j => e (k j)) (fun j => f (k j))
      (fun j => (r (k j)).repr (w j)) (he.reindex k) (hf.reindex k) hu
    apply ((Word.bit _ true).append ha).congr
    intro j
    rw [hk]
    rfl

end Ready


end GI.RAM.First.Quartic.Inflation.Affine.Mixed.UnitRAM
