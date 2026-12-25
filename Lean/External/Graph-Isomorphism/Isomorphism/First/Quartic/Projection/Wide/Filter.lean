module

public import Isomorphism.First.Quartic.Projection.Wide.Visible
public import Isomorphism.First.Quartic.Projection.Wide.Graph
public import Isomorphism.First.Quartic.Projection.Listed.Compute

@[expose] public section

/-!
# One affine filter of a correlated coset

The two matching copies are the input to the same equality solver as
in the small quotient case. For an absent coset the temporary input
is the identity singleton, and the output tag remains absent.
-/

namespace GI.RAM.QuarticProjection.Wide

open GI.Faithful GI.Position.Equalizer Formula ShortRead

section Argument

variable {d : ℕ} {t : TopQuestion d} (m : t.Matched)

def argument := m.data.answer.getD ⟨[],1⟩

theorem valid : (argument m).solutions ⊆ t.matching := by
  unfold argument
  cases h : m.data.answer with
  | none =>
    intro g hg
    change g ∈ (⟨[],1⟩ : GeneratorCoset (t.Source × t.Source)).solutions at hg
    have he : g = 1 := by
      simpa [GeneratorCoset.solutions,mem_rightSet,listGroup] using hg
    exact he.symm ▸ t.matching.one_mem
  | some z =>
    have hsub := m.valid
    rw [h] at hsub
    exact hsub

theorem step_eq (j : ℕ) (hj : 0 < j) :
    (if (Cyclic.pairs t m.data).headD false then
      Cyclic.pairs t (t.reducePair j hj (argument m) (valid m)) else [false]) =
      Cyclic.pairs t (m.step j hj).data := by
  rcases m with ⟨⟨_|p,n⟩,h⟩ <;> rfl

end Argument

variable {α : Type} {Γ : Context α} {d j B : α → ℕ} {t : ∀ a, TopQuestion (d a)}

theorem filter (m : ∀ a, (t a).Matched)
    (p : ShortRead.Packet Γ (fun a => (t a).packet))
    (hj : Num Γ j) (hp : ∀ a, 0 < j a) (hb : Num Γ B) (hbound : ∀ a, 2^(t a).q ≤ B a)
    (hr : Word Γ (fun a => Cyclic.pairs (t a) (m a).data)) :
    Word Γ (fun a => Cyclic.pairs (t a) ((m a).step (j a) (hp a)).data) := by
  let M := fun a => model (t a) (j a) (hp a)
  let V := visible (t := t) p hj hp hb hbound
  let r : ∀ a, Report ((M a).S × (M a).S) := fun a =>
    ⟨some ((CompareGraph.typed (argument (m a)) (valid (m a))).project
      (CompareGraph.pair (t a).diagonal)),0⟩
  let u := fun a => Wreath.square (t a).faithful
  have hn := Cyclic.points_num (t := t) p
  have src := Pullback.content u (fun a => (m a).data.answer) (hn.add hn) hr
  have h : Word Γ (fun a => (M a).answer (r a).answer) :=
    (Word.bit Γ true).append (graph (t := t) (fun a => argument (m a))
      (fun a => valid (m a)) hn src)
  have full := Listed.filter_word M r V h
  let z := fun a =>
    (Positions.filterPairs (M a).R (Positions.numbers (M a).q) (r a)).answer
  have back : Word Γ (fun a => Cyclic.pairs (t a)
      ((t a).reducePair (j a) (hp a) (argument (m a)) (valid (m a)))) :=
    ungraph u (fun a => (t a).matching) z (hn.add hn) full
  exact (hr.iteTop back (Word.bit Γ false)).congr fun a => step_eq (m a) _ (hp a)

end GI.RAM.QuarticProjection.Wide
