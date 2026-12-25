module

public import Isomorphism.LogSquared.FrameRAM.TailInput

@[expose] public section

/-! # A single affine solve and the shift into the original paired coset -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM.ListedPair

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open GI.Faithful GI.FiniteAlgebra.Transport GI.Position GI.Position.Batches
open scoped _root_.Classical

open GI.FiniteAlgebra GI.FiniteAlgebra.Dispatch
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic
open GI.Faithful.Ordinary.Matching GI.Auxiliary.SingleExponential.Central.Encoding
open GI.RAM.Quartic.Elimination GI.RAM.QuarticProjection
namespace Tail
variable {α : Type} {Γ : Formula.Context α} {n m : α → ℕ}
    {S : α → Type} [∀ i, Group (S i)] {u : ∀ i, S i →* Perm (n i)}
    {ψ : ∀ i, S i →* Perm (m i)}

variable (h : Observe Γ u ψ) (hu : ∀ i, Function.Injective (u i))
    (hs : ∀ i, Group.IsSolvable (ψ i).range)
    (c : ∀ i, GeneratorCoset (S i × S i))

include h
theorem charged (hw : Word Γ (fun i => Pullback.coset (Wreath.square (u i)) (c i))) :
    Word Γ (fun i => Pullback.reply (Wreath.square (u i))
      (finish (u i) (hu i) (ψ i) (hs i) (c i))) := by
  let v := fun i => Wreath.square (u i)
  have hd := h.degree.add h.degree
  obtain ⟨hl,hr⟩ := Pullback.parts v c hd hw
  let q := fun i => job (u i) (hu i) (ψ i) (hs i) (c i)
  have ans := Solvable.solver (X := q) (input h hu hs c hl hr)
  apply sharedShift v (fun i => sub (c i)) (fun i => (c i).rep)
    (fun i => (q i).solve.answer) hd hr
  exact ans.congr fun i => congrArg (fun w : (listGroup (c i).generators) →* Perm (n i+n i) =>
    Solvable.reply w (q i).solve.answer) (act_eq (u i) (hu i) (ψ i) (hs i) (c i))

theorem run (z : ∀ i, Option (GeneratorCoset (S i × S i)))
    (hw : Word Γ (fun i => Pullback.reply (Wreath.square (u i)) (z i))) :
    Word Γ (fun i => Pullback.reply (Wreath.square (u i))
      (narrow (u i) (hu i) (ψ i) (hs i) (z i))) := by
  let v := fun i => Wreath.square (u i)
  have hd := h.degree.add h.degree
  have a := charged h hu hs (fun i => (z i).getD ⟨[],1⟩) (Pullback.content v z hd hw)
  apply (hw.iteTop a (Word.bit _ false)).congr
  intro i
  cases z i <;> rfl

end Tail

end GI.LogSquared.FrameRAM.ListedPair
end
