module

public import Isomorphism.First.Quartic.Ordinary.RowReturn.Pull
public import Isomorphism.First.Quartic.Projection.Wide.Lifting
public import GIReduce.Bound.Height.Joined.Pull

@[expose] public section

/-!
# Reconstructing the first coordinate after an ordinary quotient call

An ordinary call solves the intersection after saturation by a relation
list. Reconstruct the two correlated coordinates by adjusting every
returned generator, retain the first coordinate and compress it. The
same computation applies to the early and late relation lists.
-/

noncomputable section

namespace GI.Quartic.OrdinaryRAM.Regular.Rows.Paired

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.Faithful GI.Faithful.Linked GI.RAM.ShortRead

variable {G : Type} [Group G] {d m : ℕ}

def unpair (R : Numbered d m G) (l : List G)
    (z old y : GeneratorCoset G) : GeneratorCoset G :=
  (Adjust.liftPair l z old (RightAction.ofPerm R.action) (List.finRange m) y).project
    (MonoidHom.fst _ _)

section

variable {α : Type} {Γ : Formula.Context α} {G : α → Type} [∀ i, Group (G i)]
    {d m : α → ℕ} (R : ∀ i, Numbered (d i) (m i) (G i)) (l : ∀ i, List (G i))
    (z old : ∀ i, GeneratorCoset (G i)) (y : ∀ i, Answer (G i))

theorem restored (hm : Num Γ m)
    (hl : PermList Γ (fun i => (l i).map (R i).action))
    (hz : Word Γ (fun i => Pullback.coset (R i).action (z i)))
    (ho : Word Γ (fun i => Pullback.coset (R i).action (old i)))
    (hy : Word Γ (fun i => Pullback.reply (R i).action (y i))) :
    Word Γ (fun i => Pullback.reply (R i).action (Tables.shrink (R i)
      ((y i).map (unpair (R i) (l i) (z i) (old i))))) := by
  let u := fun i => (R i).action
  let a := fun i => (y i).getD ⟨[],1⟩
  let w := fun i => Adjust.liftPair (l i) (z i) (old i)
    (RightAction.ofPerm (u i)) (List.finRange (m i)) (a i)
  have h := QuarticProjection.Wide.Joint.liftPair u (fun i => (R i).injective)
    l hm hl z old a hz ho (Pullback.content u y hm hy)
  have hp := Pullback.first u w hm h
  apply shorten R _ hm
  apply (hy.iteTop ((Word.bit Γ true).append hp) (Word.bit Γ false)).congr
  intro i
  dsimp only [w,a]
  cases y i <;> rfl

end

end GI.Quartic.OrdinaryRAM.Regular.Rows.Paired

