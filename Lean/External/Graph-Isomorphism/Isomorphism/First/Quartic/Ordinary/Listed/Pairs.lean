module

public import Isomorphism.First.Quartic.Ordinary.Listed.Coset
public import Isomorphism.First.Quartic.Projection.Listed.Parts

@[expose] public section

/-!
# Optional paired replies in the two numberings

A negative reply is one bit in either format. On success, the
conversion preserves all generators and the representative.
-/

namespace GI.Quartic.Large.Linear.Engine.Pairs

open GI.RAM GI.RAM.Formula GI.Faithful

variable {α : Type} {Γ : Context α}

private theorem optional {β γ δ : α → Type}
    (z : ∀ i, Option (β i)) (c : ∀ i, Codec (γ i)) (d : ∀ i, Codec (δ i))
    (f : ∀ i, β i → γ i) (g : ∀ i, β i → δ i)
    (convert : ∀ {ρ : Type} (e : ρ → α) (a : ∀ j, β (e j)),
      Word (Γ.reindex e) (fun j => (c (e j)).put (f (e j) (a j))) →
      Word (Γ.reindex e) (fun j => (d (e j)).put (g (e j) (a j))))
    (h : Word Γ (fun i => (c i).option.put ((z i).map (f i)))) :
    Word Γ (fun i => (d i).option.put ((z i).map (g i))) := by
  refine QuarticProjection.Listed.Parts.top h ?_ ?_
  · intro ρ e he
    have has (j : ρ) : ∃ a, z (e j) = some a := by
      specialize he j
      cases hz : z (e j) with
      | none => rw [hz] at he; contradiction
      | some a => exact ⟨a,rfl⟩
    choose a ha using has
    have read : Word (Γ.reindex e) (fun j => (c (e j)).put (f (e j) (a j))) := by
      apply ((h.reindex e).drop (Num.const _ 1)).congr
      intro j
      dsimp only [Function.comp_apply]
      rw [ha]
      rfl
    apply ((Word.bit _ true).append (convert e a read)).congr
    intro j
    rw [ha]
    rfl
  intro ρ e he
  apply (Word.bit _ false).congr
  intro j
  specialize he j
  cases hz : z (e j) with
  | none => rfl
  | some a => rw [hz] at he; contradiction

theorem convert (x : α → Sample) (z : ∀ i, (x i).t.Pairs)
    (hn : Num Γ (fun i => (x i).j.degree)) :
    AtPairs Γ x z ↔ Word Γ (fun i => QuarticProjection.Cyclic.pairs (x i).t (z i)) := by
  let c := fun i => (row (x i)).list.pair (row (x i))
  let d := fun i => Payload.cosetCodec ((x i).t.points + (x i).t.points)
  let f := fun i (a : GeneratorCoset (Item (x i))) =>
    (a.generators.map (x i).twin,(x i).twin a.rep)
  let g := fun i => GeneratorCoset.project (action (x i))
  exact ⟨optional (fun i => (z i).answer) c d f g
      (fun e a => (coset (fun j => x (e j)) a (hn.reindex e)).mp),
    optional (fun i => (z i).answer) d c g f
      (fun e a => (coset (fun j => x (e j)) a (hn.reindex e)).mpr)⟩

end GI.Quartic.Large.Linear.Engine.Pairs
