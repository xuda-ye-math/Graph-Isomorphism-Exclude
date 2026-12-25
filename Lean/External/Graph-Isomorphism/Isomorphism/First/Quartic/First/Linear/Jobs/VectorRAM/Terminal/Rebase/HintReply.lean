module

public import GIReduce.Vector.Homogeneous.Quartic.Terminal.Recover
public import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Reply

@[expose] public section

/-!
# Recovering a projected terminal answer

Changing the hidden subgroup does not change either faithful coordinate.
Validity removes truncation at the hinted question's own bound. Then the
ordinary two-coordinate reader and the original compressor apply.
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

theorem hintResponse (z : ∀ j, ((H j).request (w j) (h j)).Reply)
    (hz : ∀ j, ((H j).request (w j) (h j)).Good (z j))
    (hw : Word Γ (fun j => ((H j).request (w j) (h j)).encode))
    (ha : Word Γ (fun j => ((H j).request (w j) (h j)).wireReply (z j))) :
    Word Γ (fun j => (w j).problem.response (addAuxiliary (R j) (w j).extra)
      ((H j).recover (w j) (h j) (z j))) := by
  let r := fun j => (H j).request (w j) (h j)
  obtain ⟨top,small⟩ := parseShort (r := r) hw
  have sh : Shape Γ (fun j => request (R j) (w j)) := ⟨top.blocks,top.degree,small.degree⟩
  let B := fun j => (w j).problem.group (addAuxiliary (R j) (w j).extra)
  let φ := fun j => backward (R j) (w j)
  let a := fun j => (z j).getD ⟨[],1⟩
  let source := fun j => (r j).onSource
  obtain ⟨gs,rep⟩ := Pullback.parts source a sh.degree
    (Pullback.content source z sh.degree ha)
  have coset : Word Γ (fun j => Pullback.coset (B j).action ((a j).project (φ j))) :=
    Word.append (TableRAM.mergeList R w sh (fun j => (a j).generators) gs)
      (TableRAM.merge R w sh (fun j => (a j).rep) rep)
  let wire := fun j => ((H j).truncate (w j) (h j) (z j)).map (GeneratorCoset.project (φ j))
  have raw : Word Γ (fun j => Pullback.reply (B j).action (wire j)) := by
    apply (ha.iteTop ((Word.bit Γ true).append coset) (Word.bit Γ false)).congr
    intro j
    dsimp only [wire,a]
    rw [(H j).truncate_exact (w j) (h j) (z j) (hz j)]
    cases z j <;> rfl
  exact QuarticProjection.Cyclic.shorten (fun j => (B j).action)
    (fun j => (B j).injective) (fun j => Fibers.member (B j)) (fun j => Fibers.member_spec (B j))
    wire (sh.blocks.add (sh.blocks.mul (sh.top.add sh.small))) raw

end GI.Quartic.Large.Linear.Jobs.VectorRAM.Endgame.Rebase
