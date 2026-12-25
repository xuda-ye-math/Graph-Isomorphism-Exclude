module

public import GIReduce.Bound.Layers.Compare
public import GIReduce.Bound.Quartic.Inflation.Transport.Core

@[expose] public section

/-!
# The outer action on identity marks

For a pair on the graph of the diagonal map, the first component acts
on the identity marks by its outer permutation alone.
-/

namespace GI.Faithful.Layer.Marked

open GI.Position GI.Position.Equalizer

variable {G H S : Type} [Group G] [Group H] [Group S] {q : ℕ}
    (p : S →* Wreath G (Fin q)) (f : G →* H)

def outerAction : matched p f →* Wreath Unit (Fin q) :=
  (Wreath.map (Fin q) (1 : Equiv.Perm f.ker →* Unit)).comp (motion p f)

theorem outer_apply (z : matched p f) :
    (outerAction p f z).outer = (p z.val.1).outer := rfl

def embed : Fin q ↪ Points f q :=
  ⟨fun i => (i,1), fun _ _ h => congrArg Prod.fst h⟩

theorem act (I : Finset (Fin q)) (z : matched p f × matched p f)
    (hz : z ∈ (MarkedGraph.graph (diagonal p f)).range) :
    (Equalizer.positions (target p f)).act (I.map (embed f)) z =
      ((Equalizer.positions (outerAction p f)).act I z).map (embed f) := by
  obtain ⟨r,rfl⟩ := hz
  change (I.map (embed f)).map (((action p f).toPerm (diagonal p f r))⁻¹).toEmbedding =
    (I.map ((p r.val.1).outer⁻¹).toEmbedding).map (embed f)
  rw [Finset.map_map, Finset.map_map]
  congr 1
  apply Function.Embedding.ext
  intro i
  exact ((action p f).inv_toPerm_apply _ _).trans (diagonal_mark p f r i)

end GI.Faithful.Layer.Marked
