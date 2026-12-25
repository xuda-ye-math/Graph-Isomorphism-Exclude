module

public import Isomorphism.LogSquared.FrameRAM.ImageRead

@[expose] public section

/-! # Restore a tagged image solution in the original row numbering -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

namespace Node
attribute [local instance] restrict tower
variable {a : α → Node}

open GI.Service GI.LogSquared.Positions
open GI.LogSquared.Wide.Wire.CoordinatePlay.PrefixRead
open scoped _root_.Classical
namespace Sheet
variable {b : α → Sheet}

open GI.RAM.First.Quartic.Inflation.Affine.Mixed
variable {l : ∀ i, List (b i).node.v.P.I} {D : ∀ i, (b i).node.Book (l i)}

variable {w : ∀ i, (b i).Hit} {x : ∀ i, (b i).Mark} {t : ∀ i, (b i).group}

open GI.RAM.ShortRead
variable {u : ∀ i, Numbering (x i)}

private theorem fromStored (h : Projected Γ D w x t u)
    (r : ∀ i, Option (GeneratorCoset (image (x i))))
    (hr : ∀ i, answers (r i) = (w i).required (x i) (t i))
    (hw : Word Γ (fun i => Pullback.reply (u i).act (r i))) :
    Word Γ (fun i => Solvable.reply (atRow (x i))
      ((u i).recover (D i) (w i) (t i) (r i) (hr i)).answer) := by
  let p := fun i => atRow (x i)
  let q := fun i => (u i).act
  let g := fun i => send (x i)
  let s := fun i => stabilizerGens (D i) (w i) (x i)
  let c := fun i => (r i).getD ⟨[],1⟩
  have z := Pullback.pull p q (fun i => atRow_inj (x i)) (fun i => (u i).faithful)
    g (fun i => ⟨s i,1⟩) c h.data.degree h.width
    (topWord p s h.data.degree h.stabilizer)
    (topWord (fun i => (q i).comp (g i)) s h.width h.rows)
    (Pullback.content q r h.width hw)
  apply (hw.iteTop ((Word.bit Γ true).append z) (Word.bit Γ false)).congr
  intro i
  dsimp only [c, Numbering.recover]
  cases r i <;> rfl

theorem Projected.restore (h : Projected Γ D w x t u)
    (r : ∀ i, Option (GeneratorCoset (image (x i))))
    (hr : ∀ i, answers (r i) = (w i).required (x i) (t i))
    (hw : Word Γ (fun i => Pullback.reply (u i).act (r i))) :
    Word Γ (fun i => Solvable.reply (atRow (x i))
      ((u i).recover (D i) (w i) (t i) (r i) (hr i)).answer) := by
  let Ω := Γ.adjoin (fun i => Pullback.reply (u i).act (r i))
  have inc : Inclusion Γ Ω id := ⟨some,fun _ _ => rfl⟩
  have d : Projected Ω D w x t u :=
    ⟨⟨h.toDisplay.pull inc,h.mark.weaken inc,h.tail.weaken inc,h.stabilizer.weaken inc⟩,
      h.width.weaken inc,h.rows.weaken inc⟩
  exact hw.letWord (fromStored d r hr (Word.input Ω none))

end Sheet

end Node

end GI.LogSquared.FrameRAM
end
