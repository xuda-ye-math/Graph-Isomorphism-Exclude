module

public import Isomorphism.First.Quartic.Projection.Inflation.Listed.Graph
public import GIMachine.First.Quartic.Projection.Listed.Anchor.Layer

@[expose] public section

/-!
# Input and output of the marked comparison

Given any coset inside the matched subgroup, the graph is computed
in the original numbering. The return word drops the diagonal copy,
retaining all correlations in the second component of the graph.
-/

namespace GI.RAM.QuarticProjection.Inflation.Marked

open GI.Faithful Formula First ShortRead Listed.Anchor

variable {d : ℕ} (t : TopQuestion d) (B U : Layer.Slice t.J) (hu : B.group ≤ U.group)

abbrev action := (Wreath.square t.faithful).comp (accepted t B U hu).subtype

theorem action_injective : Function.Injective (action t B U hu) :=
  (Wreath.square_injective _ t.faithful_injective).comp (accepted t B U hu).subtype_injective

abbrev diagonal := Layer.diagonal (t.quotient B) (B.passage U hu)

abbrev graph (a : GeneratorCoset (t.Source × t.Source)) (ha : a.solutions ⊆ accepted t B U hu) :=
  (CompareGraph.typed a ha).project (MarkedGraph.graph (diagonal t B U hu))

section Formula

variable {α : Type} {Γ : Context α} {d : α → ℕ} (t : ∀ i, TopQuestion (d i))
    (B U : ∀ i, Layer.Slice (t i).J) (hu : ∀ i, (B i).group ≤ (U i).group)

theorem graph_word (a : ∀ i, GeneratorCoset ((t i).Source × (t i).Source))
    (ha : ∀ i, (a i).solutions ⊆ accepted (t i) (B i) (U i) (hu i))
    (hn : Num Γ (fun i => (t i).points))
    (hp : Word Γ (fun i => Pullback.coset (Wreath.square (t i).faithful) (a i))) :
    Word Γ (fun i => Pullback.coset (Wreath.square (action (t i) (B i) (U i) (hu i)))
      (graph (t i) (B i) (U i) (hu i) (a i) (ha i))) := by
  let u := fun i => action (t i) (B i) (U i) (hu i)
  let f := fun i => MarkedGraph.graph (diagonal (t i) (B i) (U i) (hu i))
  let p := fun i => CompareGraph.typed (a i) (ha i)
  have ht := typed (fun i => Wreath.square (t i).faithful)
    (fun i => accepted (t i) (B i) (U i) (hu i)) a ha hp
  refine project (fun i => Wreath.square (u i)) f p ?_
  refine renumber u _ p (hn.add hn) ?_ ht
  intro β Δ e g inc h
  have n := hn.weaken inc
  have l := (Cyclic.blocks (u := fun b => (t (e b)).faithful) (fun b => (g b).val) n h).1
  exact block_table (n.add n) (n.add n) (block_table n n l l) h

theorem back_word (z : ∀ i, Option (GeneratorCoset
      (accepted (t i) (B i) (U i) (hu i) × accepted (t i) (B i) (U i) (hu i))))
    (hn : Num Γ (fun i => (t i).points))
    (hz : Word Γ (fun i => Pullback.reply (Wreath.square (action (t i) (B i) (U i) (hu i)))
      (z i))) :
    Word Γ (fun i => Pullback.reply (Wreath.square (t i).faithful)
      ((z i).map (GeneratorCoset.project (MarkedGraph.back (accepted (t i) (B i) (U i) (hu i)))))) := by
  let u := fun i => action (t i) (B i) (U i) (hu i)
  let c := fun i => (z i).getD ⟨[],1⟩
  have n := hn.add hn
  have h := second u c n (Pullback.content (fun i => Wreath.square (u i)) z (n.add n) hz)
  have out := project (fun i => Wreath.square (t i).faithful)
    (fun i => MarkedGraph.back (accepted (t i) (B i) (U i) (hu i))) c h
  apply (hz.iteTop ((Word.bit _ true).append out) (Word.bit _ false)).congr
  intro i
  dsimp only [c]
  cases z i <;> rfl

end Formula

end GI.RAM.QuarticProjection.Inflation.Marked
