module

public import Isomorphism.First.Quartic.First.Linear.Jobs.VectorRAM.Terminal.Rebase.HintRows

@[expose] public section

/-!
# Transmitting a terminal question with its hidden subgroup

The wire changes in two places. Compress the ambient, relation and lift
lists independently, then append the hidden generator rows to both
operand lists. The representative rows do not change.
-/

noncomputable section

namespace GI.Quartic.Large.Linear.Jobs.VectorRAM.Endgame.Rebase

open GI.RAM GI.RAM.Formula GI.RAM.First.Image GI.Faithful GI.Tables
open GI.Vector.Homogeneous.Terminal
open GI.Faithful.Ordinary.Table (request)

open GI.RAM.ShortRead GI.Faithful.Ordinary.Table

variable {α : Type} {Γ : Context α} {k s d : α → ℕ}
    {G L : α → Type} [∀ j, Group (G j)] [∀ j, Group (L j)]
    {μ : ∀ j, G j →* L j}
    (R : ∀ j, Numbered (k j) (s j) (G j))
    (H : ∀ j, Hint (d j) (R j) (μ j)) (w : ∀ j, Tables.Question (k j) (G j))
    (h : ∀ j, Small (d j) (w j))

private theorem enlarge (sh : Shape Γ (fun j => (H j).request (w j) (h j)))
    (c : ∀ j, GeneratorCoset (w j).problem.Source)
    (hs : PermList Γ (fun j => (((H j).letters (w j)).map (forward (R j) (w j))).map
      ((H j).request (w j) (h j)).onSource))
    (hc : Word Γ (fun j => Pullback.coset (request (R j) (w j)).onSource
      ((c j).project (forward (R j) (w j))))) :
    Word Γ (fun j => Pullback.coset ((H j).request (w j) (h j)).onSource
      ((H j).send (w j) (c j))) := by
  obtain ⟨gs,rep⟩ := Pullback.parts (fun j => (request (R j) (w j)).onSource)
    (fun j => (c j).project (forward (R j) (w j))) sh.degree hc
  apply (Word.append (gs.append hs) rep).congr
  intro j
  simp only [Pullback.coset, Hint.send, Hint.saturate, GeneratorCoset.project,
    List.map_append]
  erw [List.map_append]
  rfl

theorem hintQuestion
    (cover : PermList Γ (fun j => (R j).gens.map (R j).action))
    (rel : PermList Γ (fun j => (H j).relations.map (R j).action))
    (lifts : PermList Γ (fun j => (H j).lifts.map (R j).action))
    (hw : Word Γ (fun j => (request (R j) (w j)).encode)) :
    Word Γ (fun j => ((H j).request (w j) (h j)).encode) := by
  let r := fun j => request (R j) (w j)
  obtain ⟨top,localRows⟩ := parseShort (r := r) hw
  have old := shape (r := r) top localRows
  have sh : Shape Γ (fun j => (H j).request (w j) (h j)) :=
    ⟨old.blocks,old.top,old.small⟩
  have gs := hintList R (fun j => (R j).gens) old.top cover
  have rs := hintList R (fun j => (H j).relations) old.top rel
  have ls := hintList R (fun j => (H j).lifts) old.top lifts
  have extra := hintLetters R H w h sh rel
  exact TableRAM.encode sh gs rs ls localRows.gens
    (enlarge R H w h sh (fun j => (w j).problem.left) extra
      (old.coset (fun j => (r j).left) top.left localRows.left))
    (enlarge R H w h sh (fun j => (w j).problem.right) extra
      (old.coset (fun j => (r j).right) top.right localRows.right))

end GI.Quartic.Large.Linear.Jobs.VectorRAM.Endgame.Rebase
