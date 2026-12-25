module

public import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Packet
public import Isomorphism.First.Alternative.Short.Number.Coset
public import GIReduce.Bound.LogSquared.Wide.Acquire

@[expose] public section

/-!
# Compressing a two-column packet in the joint action

The selected generators are computed on the disjoint union before
the two projections are written back. Compressing the columns
separately would not preserve their common generator index.
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open GI.Faithful
variable {α : Type} {Γ : Context α} {d D s : α → ℕ}
    {G : α → Type} [∀ i, Group (G i)]

variable {u : ∀ i, Short (D i)}

theorem small_word (sh : Shape Γ u) (x : ∀ i, GeneratorCoset (u i).Source)
    (hx : Word Γ (fun i => Pullback.coset (u i).onSource (x i))) :
    Word Γ (fun i => Pullback.coset (u i).onSource (small (u i) (x i))) := by
  obtain ⟨gs,rep⟩ := Pullback.parts (fun i => (u i).onSource) x sh.degree hx
  have g : PermList Γ (fun i => (small (u i) (x i)).generators.map (u i).onSource) := by
    apply Word.congr (gs.compressed sh.degree)
    intro i
    exact congrArg (Codec.permutation _).list.put
      (Tables.Fibers.compress_map (u i).numbered (x i).generators).symm
  exact Word.append g rep

theorem packed_word (hw : Word Γ (fun i => (u i).encode)) :
    Word Γ (fun i => (pack (u i)).encode) := by
  obtain ⟨t,l⟩ := parseShort (r := u) hw
  have sh := shape (r := u) t l
  have a := sh.coset (fun i => (u i).left) t.left l.left
  have b := sh.coset (fun i => (u i).right) t.right l.right
  exact GI.Quartic.TableRAM.encode (r := fun i => pack (u i)) ⟨sh.blocks,sh.top,sh.small⟩
    t.gens t.rels t.lifts l.gens (small_word sh _ a) (small_word sh _ b)

end GI.LogSquared.Wide.Wire
end
