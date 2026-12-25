module

public import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Lifted.One
public import Isomorphism.First.Alternative.Short.Pullback.Finish
public import Isomorphism.First.Alternative.Short.Read.Result
public import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Rows
public import GIMachine.First.Quartic.Projection.Listed.Anchor.Coordinates
public import GIMachine.First.Atom.Probe.Tables

@[expose] public section

/-!
# Reading an exact diagonal coset from a projected reply

A numbered wreath permutation stores the local action of a block
at its inverse image. Read that row once for each possible destination,
retaining the outer permutation. Traverse the generators in their
original order and compress the concatenation of all copies.
-/

noncomputable section

namespace GI.Quartic.TableRAM.Lifted.Decoder

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.Faithful GI.Tables GI.Vector.Homogeneous.Terminal


variable {α : Type} {Γ : Context α} {d s q : α → ℕ} {G : α → Type}
    [∀ j, Group (G j)] (R : ∀ j, Numbered (d j) (s j) (G j))

private theorem row (x : ∀ j, Wreath (G j) (Fin (q j))) (a : ∀ j, Fin (q j))
    (hs : Num Γ s) (hq : Num Γ q) (ha : Num Γ (fun j => (a j).val))
    (hx : Scan.Table Γ (fun j => Blocks.number (R j) (q j) (x j))) :
    Scan.Table Γ (fun j => Blocks.number (R j) (q j) (Diagonal.copy (a j) (x j))) := by
  have hr := TableRAM.rows R x hs hq hx
  have hb := QuarticProjection.Listed.Anchor.local_table R x a hq hs ha hx
  exact ShortRead.row_table R (fun j => Diagonal.copy (a j) (x j)) hs hq
    ⟨hr.outer,hb.liftFin q⟩

private theorem copies (x : ∀ j, Wreath (G j) (Fin (q j)))
    (hs : Num Γ s) (hq : Num Γ q)
    (hx : Scan.Table Γ (fun j => Blocks.number (R j) (q j) (x j))) :
    PermList Γ (fun j => (List.finRange (q j)).map fun i =>
      Blocks.number (R j) (q j) (Diagonal.copy i (x j))) := by
  let l := fun j => List.finRange (q j)
  let n := fun j => (l j).length
  have hn : Num Γ n := hq.congr fun _ => List.length_finRange.symm
  refine Atom.Probe.mapTables (l := l) (n := fun j => q j + q j * s j)
    (fun j i => Blocks.number (R j) (q j) (Diagonal.copy i (x j))) hn ?_
  refine row (q := fun z : Σ j, Fin (n j) => q z.1) (fun z => R z.1) (fun z => x z.1) (fun z => (l z.1).get z.2)
    (hs.liftFin n) (hq.liftFin n) ?_ (hx.liftFin n)
  apply (Num.finIndex Γ n).congr
  intro z
  simp [l,n]

private theorem letters (l : ∀ j, List (Wreath (G j) (Fin (q j))))
    (hs : Num Γ s) (hq : Num Γ q)
    (hl : PermList Γ (fun j => (l j).map (Blocks.number (R j) (q j)))) :
    PermList Γ (fun j => (Diagonal.letters (l j)).map (Blocks.number (R j) (q j))) := by
  let n := fun j => (l j).length
  let f := fun j => ⇑(Blocks.number (R j) (q j))
  have hn := Atom.Probe.count (l := l) (f := f) hl
  have hx := Atom.Probe.entries (l := l) (f := f) hl (hq.add (hq.mul hs))
  have h := copies (Γ := Γ.bindFin n) (q := fun z => q z.1)
    (fun z => R z.1) (fun z => (l z.1).get z.2)
    (hs.liftFin n) (hq.liftFin n) hx
  have hle := Atom.Probe.collect (l := l) (n := fun j => q j + q j * s j) (fun j x =>
    (List.finRange (q j)).map fun i => Blocks.number (R j) (q j) (Diagonal.copy i x)) hn h
  refine Word.congr hle ?_
  intro j
  dsimp only
  simp only [Diagonal.letters,List.map_flatMap,List.map_map,Function.comp_def]

private theorem decode (p : ∀ j, WreathRequest (d j) (G j))
    (z : ∀ j, (p j).Reply) (hs : Num Γ s) (hq : Num Γ (fun j => (p j).q))
    (hz : Word Γ (fun j => (p j).response (R j) (z j))) :
    Word Γ (fun j => (p j).response (R j)
      (shrink ((p j).group (R j)) ((z j).map (Diagonal.recover ⟨0,(p j).positive⟩)))) := by
  let u := fun j => ((p j).group (R j)).action
  let c := fun j => (z j).getD ⟨[],1⟩
  have hm := hq.add (hq.mul hs)
  have hc := ShortRead.Pullback.content u z hm hz
  obtain ⟨hl,hx⟩ := ShortRead.Pullback.parts u c hm hc
  have h := letters R (fun j => (c j).generators) hs hq hl
  have hr := row R (fun j => (c j).rep) (fun j => ⟨0,(p j).positive⟩) hs hq (Num.const _ 0) hx
  have ht : PermList Γ (fun j =>
      (Fibers.compress ((p j).group (R j)) (Diagonal.letters (c j).generators)).map (u j)) := by
    apply Word.congr (h.compressed hm)
    intro j
    dsimp only [u]
    rw [Fibers.compress_map]
    rfl
  apply (hz.iteTop ((Word.bit _ true).append (Word.append ht hr)) (Word.bit _ false)).congr
  intro j
  dsimp only [c]
  cases z j <;> rfl

theorem read {L : α → Type} [∀ j, Group (L j)]
    (w : ∀ j, Tables.Question (d j) (G j)) (μ : ∀ j, G j →* L j)
    (z : ∀ j, (w j).Reply) (sound : ∀ j, Projected (s j) (μ j) (w j) (z j))
    (hw : Word Γ (fun j => (Ordinary.Table.request (R j) (w j)).encode))
    (hz : Word Γ (fun j => (w j).problem.response (addAuxiliary (R j) (w j).extra) (z j))) :
    Word Γ (fun j => (w j).problem.response (addAuxiliary (R j) (w j).extra)
      (Translate.Enumeration.read (R j) (w j) (z j))) := by
  obtain ⟨main,aux⟩ := ShortRead.parseShort
    (r := fun j => Ordinary.Table.request (R j) (w j)) hw
  have hq : Num Γ (fun j => (w j).problem.q) := main.blocks
  have hs : Num Γ (fun j => s j + (w j).extra.degree) := main.degree.add aux.degree
  have h := decode (fun j => addAuxiliary (R j) (w j).extra) (fun j => (w j).problem)
    z hs hq hz
  apply (Word.iteEq hq (Num.const _ 1) hz h).congr
  intro j
  rw [Translate.Enumeration.read, Translate.Enumeration.trim_eq _ _ (sound j)]
  split <;> rfl

end GI.Quartic.TableRAM.Lifted.Decoder
