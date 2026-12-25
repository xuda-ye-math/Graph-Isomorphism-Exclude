module

public import Isomorphism.First.Alternative.Short.Pullback.Coset
public import GIMachine.Window.Canonical
public import GIReduce.Bound.Ordinary.Quotient
public import GITheory.Bound.Cyclic.Paired

@[expose] public section

/-!
# Compressing numbered generators and enlarged cosets

The faithful action identifies every membership decision in the
ordered compression. The representative is moved to the numbered
domain after the denominator has been appended to the generators.
-/

namespace GI.Quartic.OrdinaryRAM.Regular.Layers.Visible

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.ShortRead

variable {α : Type} {Γ : Context α}

section Numbered

variable {s d : α → ℕ} {G : α → Type} [∀ i, Group (G i)]
    (R : ∀ i, Numbered (d i) (s i) (G i)) (hn : Num Γ s)

include hn

theorem numbered (l : ∀ i, List (G i))
    (hl : PermList Γ (fun i => (l i).map (R i).action)) :
    PermList Γ (fun i => (compressWith (R i).member
      ((l i).map (R i).action.rangeRestrict)).map (R i).action.range.subtype) := by
  apply Word.congr (hl.compressed hn)
  intro i
  have h := GI.RAM.Window.compress_map (R i).action.range.subtype (R i).action.range.subtype_injective
    (R i).member_spec groupMember_spec ((l i).map (R i).action.rangeRestrict)
  rw [List.map_map] at h
  exact congrArg (Codec.permutation _).list.put h

theorem enlarged (l : ∀ i, List (G i))
    (hl : PermList Γ (fun i => (l i).map (R i).action))
    (p : ∀ i, GeneratorCoset (G i))
    (hp : Word Γ (fun i => Pullback.coset (R i).action (p i))) :
    Word Γ (fun i => Pullback.coset (R i).action.range.subtype
      ((R i).pack (Adjust.enlarge (l i) (p i)))) := by
  obtain ⟨hg,hr⟩ := Pullback.parts (fun i => (R i).action) p hn hp
  have h := numbered R hn (fun i => (p i).generators ++ l i) (by
    apply Word.congr (hg.append hl)
    intro i
    simp only [List.map_append])
  exact Word.append h hr

end Numbered

end GI.Quartic.OrdinaryRAM.Regular.Layers.Visible
