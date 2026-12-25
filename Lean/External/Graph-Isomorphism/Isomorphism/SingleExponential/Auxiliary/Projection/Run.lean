module

public import Isomorphism.SingleExponential.Auxiliary.Projection.Size

@[expose] public section

/-!
# Running the independent projection

The machine always uses twice the dimension as its iteration bound.
A report produced early is retained verbatim through the remaining
steps. A state at the end is known to be stable.
-/

noncomputable section

namespace GI.RAM.Auxiliary.SingleExponential.ProjectionRAM

open GI.FiniteAlgebra GI.Position.Batches GI.Auxiliary.Projection Module MulOpposite
open GI.Auxiliary.SingleExponential.Projected
open Formula First First.Image GI.RAM.Quartic BasisRAM

namespace Visible

variable {α β : Type} {Γ : Formula.Context α} {Δ : Formula.Context β} {q : α → Board} (h : Visible Γ q)
include h

theorem by_place (z : ∀ i, (q i).Place)
    (hz : Word Γ (fun i => (q i).wire (z i))) {w : α → Bits}
    (live : ∀ {β : Type} (f : β → α) (R : ∀ j, (q (f j)).Current),
      (∀ j, z (f j) = .inl (R j)) →
      Live (Γ.reindex f) (fun j => q (f j)) R → Word (Γ.reindex f) (fun j => w (f j)))
    (report : ∀ {β : Type} (f : β → α) (r : ∀ j, (q (f j)).Report),
      (∀ j, z (f j) = .inr (r j)) →
      Word (Γ.reindex f) (fun j => (q (f j)).result (r j)) →
      Word (Γ.reindex f) (fun j => w (f j))) : Word Γ w := by
  let P := fun i => ∃ t, z i = .inr t
  have tag : Num Γ (fun i => bit (P i)) := by
    apply (hz.iteTop (Word.bit _ true) (Word.const _ [])).length.congr
    intro i
    unfold P
    cases z i <;> simp [bit] <;> rfl
  have hw := hz.drop (Num.const _ 1)
  apply cases_word tag
  · let f := @Subtype.val α P
    choose t ht using (fun j : Subtype P => j.property)
    exact report f t ht ((hw.reindex f).congr (fun j => by rw [Function.comp_apply,show z (f j) = _ from ht j]; rfl))
  let f := @Subtype.val α (fun i => ¬ P i)
  have hr : ∀ j, ∃ t, z (f j) = .inl t := by
    intro j
    cases e : z (f j) with
    | inl t => exact ⟨_,rfl⟩
    | inr t => exact (j.property ⟨_,e⟩).elim
  choose R hR using hr
  exact live f R hR ⟨h.reindex f,(hw.reindex f).congr (fun j => by rw [Function.comp_apply,hR]; rfl)⟩

theorem move (z : ∀ i, (q i).Place) (hz : Word Γ (fun i => (q i).wire (z i))) :
    Word Γ (fun i => (q i).wire ((q i).move (z i))) := by
  apply h.by_place z hz
  · intro β f R hR l
    exact l.step.congr fun j => by rw [hR]; rfl
  · intro β f t ht w
    exact ((Word.bit _ true).append w).congr fun j => by rw [ht]; rfl

theorem last : Word Γ (fun i => (q i).wire (q i).last) := by
  let r := fun i k => (q i).move^[k] (.inl (q i).initial)
  let v := fun i k => (q i).wire (r i k)
  let Δ := (Γ.reindex (@Prod.fst α ℕ)).adjoin (fun t => v t.1 t.2)
  have inc : Inclusion Γ Δ Prod.fst := ⟨some,fun _ _ => rfl⟩
  have init : Word Γ (fun i => v i 0) := (Word.bit _ false).append h.initial.state
  have cur : Word Δ (fun t => v t.1 t.2) := Word.input Δ none
  have tick : Word Δ (fun t => v t.1 (t.2+1)) :=
    ((h.weaken inc).move (fun t => r t.1 t.2) cur).congr (fun t => by
      unfold v r
      rw [Function.iterate_succ_apply'])
  exact Word.iterate (v := v) init ((Num.const _ 2).mul h.space.size) tick h.capacity
    (fun _ _ _ => Board.wire_size _ _)

theorem project : Word Γ (fun i => (q i).result (q i).project) := by
  apply h.by_place (fun i => (q i).last) h.last
  · intro β f R hR l
    choose hs he using fun j => (q (f j)).final_state (R j) (hR j)
    exact (l.finish hs).congr fun j => congrArg (q (f j)).result (he j)
  · intro β f t ht w
    exact w.congr fun j => congrArg (q (f j)).result ((q (f j)).final_report _ (ht j))

end Visible

end GI.RAM.Auxiliary.SingleExponential.ProjectionRAM
