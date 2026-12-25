module

public import Isomorphism.First.Quartic.First.Linear.Jobs.ChartRAM.Replies

@[expose] public section

/-!
# Alignment in a paired graph

The diagonal copy of the original generators precedes generators
of the kernel in the second coordinate. Lift the second-coordinate
answer through this graph and then project the first component for
the filtering variant.
-/

noncomputable section

namespace GI.Quartic.Large.Linear.Jobs.ChartRAM

open GI.RAM GI.RAM.First GI.RAM.Formula GI.RAM.First.Image GI.Faithful
open GI.Abelian.Preliminary GI.Service

open GI.RAM.ShortRead.Pullback
open GI.RAM.First.Quartic.Inflation.Affine.Principal

namespace Replies

variable {α : Type} {Γ : Context α} {G H : α → Type} [∀ i, Group (G i)] [∀ i, Group (H i)]
    {m n : α → ℕ} (u : ∀ i, G i →* Perm (m i)) (v : ∀ i, H i →* Perm (n i))
    (hu : ∀ i, Function.Injective (u i)) (hv : ∀ i, Function.Injective (v i))
    (hm : Num Γ m) (hn : Num Γ n)

open GI.Abelian.Preliminary.Cover

variable (N : ∀ i, List (G i)) (p : ∀ i, GeneratorCoset (G i))
    (hN : PermList Γ (fun i => (N i).map (u i)))
    (hp : Word Γ (fun i => coset (u i) (p i)))

include hm hN hp

theorem graph_columns :
    let P := fun i => (⟨graph (p i).generators (N i),((p i).rep,(p i).rep)⟩ :
      GeneratorCoset (G i × G i))
    Word Γ (fun i => coset (Wreath.square (u i)) (P i)) ∧
    Word Γ (fun i => coset ((u i).comp (MonoidHom.snd _ _)) (P i)) := by
  obtain ⟨hs,hr⟩ := parts u p hm hp
  let s := fun i => (p i).generators
  let l := fun i => graph (s i) (N i)
  have h₁ := lifted_first u u s N (fun _ => id) hs hN hm
  have h₂ := lifted_second u s N (fun _ => id) hN hs
  have h₃ := SumRows.join l (fun i t => (u i) t.1) (fun i t => (u i) t.2) hm hm h₁ h₂
  have h₄ := Atom.Pointwise.join_table (w := fun i => Wreath.square (u i) ((p i).rep,(p i).rep))
    hm hm hr hr (fun _ => SumRows.left _ _) (fun _ => SumRows.right _ _)
  exact ⟨Word.append h₃ h₄,Word.append h₂ hr⟩

variable (b : ∀ i, Option (GeneratorCoset (G i)))
    (hb : Word Γ (fun i => reply (u i) (b i)))

include hb hu

theorem align : Word Γ (fun i => reply (Wreath.square (u i))
    (GI.Abelian.Preliminary.Cover.align (N i) (p i) (u i) (hu i) (b i))) := by
  obtain ⟨hs,ht⟩ := graph_columns u hm N p hN hp
  exact pullAnswer (fun i => Wreath.square (u i)) u
    (fun i => Wreath.square_injective _ (hu i)) hu (hm.add hm) hm
    (fun i => MonoidHom.snd _ _) (fun i => ⟨graph (p i).generators (N i),((p i).rep,(p i).rep)⟩)
    b hs ht hb

theorem filter : Word Γ (fun i => reply (u i)
    (GI.Abelian.Preliminary.Cover.filter (N i) (p i) (u i) (hu i) (b i))) :=
  exit u hm _ (align u hu hm N p hN hp b hb)

end Replies
end GI.Quartic.Large.Linear.Jobs.ChartRAM

