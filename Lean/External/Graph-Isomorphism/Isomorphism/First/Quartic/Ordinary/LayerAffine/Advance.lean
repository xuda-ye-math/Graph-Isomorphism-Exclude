module

public import Isomorphism.First.Quartic.Ordinary.LayerAffine.Cursor
public import Isomorphism.First.Quartic.Ordinary.LayerAffine.Search
public import Isomorphism.First.Quartic.Ordinary.Slices.Result
public import Isomorphism.First.Quartic.First.Linear.Engine.Space
public import GIMachine.First.Image.Conditional

@[expose] public section

/-!
# Recovering a section by its index

The forward pass keeps only the current lower generators. The upper
endpoint remains fixed throughout this pass, and the membership test
makes all steps after the last strict section idle.
-/

noncomputable section

namespace GI.Quartic.OrdinaryRAM.Regular.Layers.Affine.Cursor

open GI.RAM GI.RAM.Formula GI.RAM.First.Image GI.Faithful GI.Faithful.Layer
open GI.Faithful.Ordinary.Elementary GI.Quartic.Large.Linear

section

variable {x : Input} (q : Cursor x)

def ended := x.F.leftover.group ≤ q.B.group

theorem idle (h : q.ended) : q.next = q := by
  rcases q with ⟨B,hb,p⟩
  cases p with
  | done => rfl
  | next w => exact (w.strict.not_ge (w.small.trans h)).elim

theorem strict (h : ¬q.ended) : q.B.group < x.F.leftover.group := by
  apply lt_of_le_not_ge _ h
  exact Series.ascending (j := x.j) (hd := x.hd) q.series

theorem found (hq : q.Built) (h : ¬q.ended) :
    q.next.B = (q.B.search x.F.leftover (q.strict h)).upper := by
  rcases q with ⟨B,hb,p⟩
  obtain ⟨he,hs,eq⟩ := hq
  change p = Series.build B x.F.leftover he hs at eq
  rw [Series.build] at eq
  change ¬x.F.leftover.group ≤ B.group at h
  rw [dite_eq_right h] at eq
  rw [eq]
  rfl

end

variable {α : Type} {Γ : Formula.Context α} {x : α → Input} {phase : Engine.Phase}
    (q : ∀ i, Cursor (x i)) (hx : Engine.Given Γ (fun i => (x i).sample) phase)
    (hb : Word Γ (fun i => (q i).B.generatorBits))
    (hu : Word Γ (fun i => (x i).F.leftover.generatorBits))

include hx hb hu

theorem test : Num Γ (fun i => bit (q i).ended) :=
  Engine.Slices.included (x := fun i => (x i).sample)
    (B := fun i => (x i).F.leftover) (U := fun i => (q i).B) hx hu hb

variable (hq : ∀ i, (q i).Built)
include hq

theorem advance : Word Γ (fun i => (q i).next.B.generatorBits) := by
  apply cases_word (P := fun i => (q i).ended) (test q hx hb hu)
  · apply (hb.reindex Subtype.val).congr
    intro i
    rw [(q i.val).idle i.property]
    rfl
  · let e := @Subtype.val α (fun i => ¬(q i).ended)
    have hs := Search.run (B := fun i => (q (e i)).B)
      (J := fun i => (x (e i)).j.base)
      (fun i => ⟨(x (e i)).F.leftover,(q (e i)).strict i.property⟩)
      ((Engine.Slices.data hx).reindex e) (hb.reindex e) (hu.reindex e)
    apply Word.congr hs
    intro i
    rw [(q i.val).found (hq _) i.property]
    rfl

theorem atIndex {n : α → ℕ} (hn : Num Γ n) :
    Word Γ (fun i => ((q i).seek (n i)).B.generatorBits) := by
  let w := fun i j => ((q i).seek j).B.generatorBits
  let Δ := (Γ.reindex (@Prod.fst α ℕ)).adjoin (fun a => w a.1 a.2)
  have sample : Engine.Given Δ (fun a => (x a.1).sample) phase :=
    hx.pull (Δ := Δ) Prod.fst some (fun _ _ => rfl)
  have step : Word Δ (fun a => w a.1 (a.2+1)) := by
    have h := advance (Γ := Δ) (x := fun a => x a.1) (fun a => (q a.1).seek a.2)
      sample (Word.input Δ none) (hu.pull Prod.fst some (fun _ _ => rfl))
      (fun a => (hq a.1).seek _)
    exact h.congr fun a => congrArg (fun c => c.B.generatorBits) ((q a.1).succ a.2).symm
  exact Word.iterate (v := w) hb hn step hx.listBound
    (fun i _ _ => (x i).sample.layer_limit _)

end GI.Quartic.OrdinaryRAM.Regular.Layers.Affine.Cursor
