module

public import Isomorphism.LogSquared.WideRAM.Embed
public import Isomorphism.First.Alternative.Short.Number.Generators

@[expose] public section

/-!
# Adjoining the top relations

The list uses every block, in order, with identity in the second
component. Its construction depends only on the shape and the
relations. In particular it precedes construction of the cosets.
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open GI.Faithful
variable {α : Type} {Γ : Context α} {d D s : α → ℕ}
    {G : α → Type} [∀ i, Group (G i)]

theorem top_relations {u : ∀ i, Short (D i)} (sh : Shape Γ u)
    (rel : PermList Γ (fun i => (u i).J.cover.relations.map (u i).J.cover.group.subtype)) :
    PermList Γ (fun i => (u i).relations.map (u i).onSource) := by
  let q := fun i => (u i).q
  have t := (sh.liftFin q).leftLetters (α := Σ i, Fin (q i)) (r := fun z => u z.1)
    (i := Sigma.snd) (l := fun z => (u z.1).J.cover.relations)
    (Num.finIndex Γ q) (rel.liftFin q)
  have rows := Atom.Strong.collectFin (m := q) (n := fun i => (u i).sourceDegree)
    (fun i => relationRows (u i)) sh.blocks t
  exact Word.congr rows fun i => congrArg (Codec.permutation _).list.put (relations_eq (u i))

theorem close_word (u : ∀ i, G i →* Perm (s i)) (l : ∀ i, List (G i))
    (x : ∀ i, GeneratorCoset (G i)) (hs : Num Γ s)
    (hl : PermList Γ (fun i => (l i).map (u i)))
    (hx : Word Γ (fun i => Pullback.coset (u i) (x i))) :
    Word Γ (fun i => Pullback.coset (u i) (Change.close (l i) (x i))) := by
  obtain ⟨g,t⟩ := Pullback.parts u x hs hx
  apply (Word.append (g.append hl) t).congr
  intro i
  simp only [Pullback.coset,Change.close,GeneratorCoset.project,List.map_append]
  rfl

theorem projected_coset {X : Type} [Group X] {Y : Type} [Group Y] {n : ℕ}
    (u : Y →* Perm n) (θ : X →* Y) (x : GeneratorCoset X) :
    Pullback.coset (u.comp θ) x = Pullback.coset u (x.project θ) := by
  simp only [Pullback.coset,GeneratorCoset.project,List.map_map]
  rfl

end GI.LogSquared.Wide.Wire
end
