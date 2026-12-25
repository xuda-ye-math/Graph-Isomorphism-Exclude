module

public import GIReduce.Bound.LogSquared.Wide.Second
public import Isomorphism.First.Quartic.Diagonal.Visible

@[expose] public section

/-!
# Computing the smaller synchronized diagonal

Project the paired coset to its first column. Include the representative
even when the generator list is empty. Only these permutations are
duplicated on the square, so the original class bound still applies.
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open GI.Faithful
variable {α : Type} {Γ : Context α} {d D s : α → ℕ}
    {G : α → Type} [∀ i, Group (G i)]

variable (u : ∀ i, G i →* Perm (s i))

theorem letters_list (p : ∀ i, GeneratorCoset (G i)) (size : Num Γ s)
    (hp : Word Γ (fun i => Pullback.coset (u i) (p i))) :
    PermList Γ (fun i => (letters (p i)).map (u i)) := by
  obtain ⟨gs,g⟩ := Pullback.parts u p size hp
  exact gs.cons g

theorem synchronized (p : ∀ i, GeneratorCoset (G i × G i)) (size : Num Γ s)
    (hp : Word Γ (fun i => Pullback.coset (Wreath.square (u i)) (p i))) :
    Word Γ (fun i => Pullback.coset (Wreath.square (u i)) (sync (p i))) := by
  let a := fun i => (p i).project (MonoidHom.fst _ _)
  have first := Pullback.first u p size hp
  have l := letters_list u a size first
  have gs := Diagonal.synchronized u size (fun i => letters (a i))
    (fun _ => id) (fun _ => id) l l
  have e := Scan.Table.identity (size.add size)
  apply (Word.append gs e).congr
  intro i
  simp only [Pullback.coset,Payload.cosetCodec,Codec.pair,Codec.via,sync,letters,a,
    GeneratorCoset.project,Paired.diagonalCoset,List.map_cons,List.map_map,Function.comp_def,map_one]
  rfl

end GI.LogSquared.Wide.Wire
end
