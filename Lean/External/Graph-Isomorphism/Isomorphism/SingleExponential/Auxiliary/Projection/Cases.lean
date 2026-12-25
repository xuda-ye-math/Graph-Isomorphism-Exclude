module

public import Isomorphism.SingleExponential.Auxiliary.Projection.Run

@[expose] public section

/-!
# Reading a projection report

The first two bits determine the four cases. The only values read
after branching are the transported target, correction matrices,
or common record actually sent in that case.
-/

noncomputable section

namespace GI.RAM.Auxiliary.SingleExponential.ProjectionRAM

open GI.FiniteAlgebra GI.Position.Batches GI.Auxiliary.Projection Module MulOpposite
open GI.Auxiliary.SingleExponential.Projected
open Formula First First.Image GI.RAM.Quartic BasisRAM

variable {α β : Type} {Γ : Formula.Context α} {Δ : Formula.Context β} {q : α → Board}

theorem by_exists {T : α → Type} {P : ∀ i, T i → Prop} {w : α → Bits}
    (h : Num Γ (fun i => bit (∃ t, P i t)))
    (yes : ∀ {β : Type} (f : β → α) (t : ∀ j, T (f j)), (∀ j, P (f j) (t j)) →
      Word (Γ.reindex f) (fun j => w (f j)))
    (no : ∀ {β : Type} (f : β → α), (∀ j, ¬ ∃ t, P (f j) t) →
      Word (Γ.reindex f) (fun j => w (f j))) : Word Γ w := by
  apply cases_word h
  · choose t ht using (fun i : {i // ∃ t, P i t} => i.property)
    exact yes _ t ht
  · exact no _ (fun j => j.property)

theorem read_question {y : ∀ i, (q i).V}
    {D : ∀ i, Subalgebra (q i).F (q i).M} {e : ∀ i, IndexedBasis (q i).F (D i)}
    (h : Visible Γ q) (hw : Word Γ (fun i => (q i).question (y i) (e i))) :
    Word Γ (fun i => (q i).vec (y i)) ∧
      Correction Γ (fun i => (q i).b) (fun i => (e i).2) := by
  obtain ⟨v,a⟩ := Double.read_join hw
  have he := Elimination.count (xs := fun i => (axes (e i).2).gens.map (D i).val) a
  exact ⟨v,h.space,⟨h.space.prime,he.congr (fun i => by
    simp only [axes,Coordinates.fromBasis,List.length_map,List.length_finRange])⟩,
    h.space.endBasis,a⟩

namespace Board

abbrev Empty (q : Board) := q.A.solutions q.B q.x q.y = ∅

theorem empty_report (q : Board) (t : q.Report)
    (hl : ¬ ∃ u, t = Outcome.left u) (hr : ¬ ∃ u, t = Outcome.right u)
    (hc : ¬ ∃ u, t = Outcome.common u) :
    ∃ he : q.Empty, t = Outcome.empty he := by
  cases t with
  | empty he => exact ⟨he,rfl⟩
  | left u => exact (hl ⟨u,rfl⟩).elim
  | right u => exact (hr ⟨u,rfl⟩).elim
  | common u => exact (hc ⟨u,rfl⟩).elim

end Board

variable (r : ∀ i, (q i).Report) (hw : Word Γ (fun i => (q i).result (r i)))
include hw

theorem commonBit : Num Γ (fun i => bit (∃ t, r i = Outcome.common t)) := by
  have h := (hw.drop (Num.const _ 1)).iteTop (Word.bit _ true) (Word.const _ [])
  apply (hw.iteTop h (Word.const _ [])).length.congr
  intro i
  cases r i <;> simp [bit,Board.result]

theorem leftBit : Num Γ (fun i => bit (∃ t, r i = Outcome.left t)) := by
  have h := (hw.drop (Num.const _ 1)).iteTop (Word.bit _ true) (Word.const _ [])
  apply (hw.iteTop (Word.const _ []) h).length.congr
  intro i
  cases r i <;> simp [bit,Board.result]

theorem rightBit : Num Γ (fun i => bit (∃ t, r i = Outcome.right t)) := by
  have h := (hw.drop (Num.const _ 1)).iteTop (Word.const _ []) (Word.bit _ true)
  apply (hw.iteTop h (Word.const _ [])).length.congr
  intro i
  cases r i <;> simp [bit,Board.result]

theorem by_report {w : α → Bits}
    (empty : ∀ {β : Type} (f : β → α) (t : ∀ j, (q (f j)).Empty),
      (∀ j, r (f j) = Outcome.empty (t j)) → Word (Γ.reindex f) (fun j => w (f j)))
    (left : ∀ {β : Type} (f : β → α) (t : ∀ j, (q (f j)).Left),
      (∀ j, r (f j) = Outcome.left (t j)) → Word (Γ.reindex f) (fun j => w (f j)))
    (right : ∀ {β : Type} (f : β → α) (t : ∀ j, (q (f j)).Right),
      (∀ j, r (f j) = Outcome.right (t j)) → Word (Γ.reindex f) (fun j => w (f j)))
    (common : ∀ {β : Type} (f : β → α) (t : ∀ j, (q (f j)).Stable),
      (∀ j, r (f j) = Outcome.common (t j)) → Word (Γ.reindex f) (fun j => w (f j))) :
    Word Γ w := by
  apply by_exists (commonBit r hw) common
  intro β f hc
  apply by_exists ((leftBit r hw).reindex f)
  · intro γ g t ht
    exact left (f ∘ g) t ht
  intro γ g hl
  apply by_exists ((rightBit r hw).reindex (f ∘ g))
  · intro δ d t ht
    exact right (f ∘ g ∘ d) t ht
  intro δ d hr
  choose t ht using fun j =>
    (q (f (g (d j)))).empty_report (r (f (g (d j)))) (hl (d j)) (hr j) (hc (g (d j)))
  exact empty (f ∘ g ∘ d) t ht

end GI.RAM.Auxiliary.SingleExponential.ProjectionRAM
