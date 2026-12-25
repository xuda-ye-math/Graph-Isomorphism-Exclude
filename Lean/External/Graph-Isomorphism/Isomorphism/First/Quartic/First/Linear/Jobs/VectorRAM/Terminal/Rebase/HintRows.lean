module

public import GIReduce.Vector.Homogeneous.Quartic.Terminal.Request
public import Isomorphism.First.Alternative.Short.Number.Generators
public import Isomorphism.First.Alternative.Short.Number.Coset
public import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Packet

@[expose] public section

/-!
# Hidden generator rows in the terminal cover

Each generator of the invisible kernel is installed independently at
every block. The forward embedding preserves this order, which lets
the terminal adapter reuse the row reader for ordinary short packets.
-/

noncomputable section

namespace GI.Quartic.Large.Linear.Jobs.VectorRAM.Endgame.Rebase

open GI.RAM GI.RAM.Formula GI.RAM.First.Image GI.Faithful GI.Tables
open GI.Vector.Homogeneous.Terminal
open GI.Faithful.Ordinary.Table (request)

open GI.RAM.ShortRead GI.Faithful.Ordinary.Table

private theorem one {G H : Type} [Group G] [Group H] (f : G →* H) {q : ℕ}
    (i : Fin q) (g : G) :
    Wreath.map (Fin q) f (Wreath.singleMap G _ i g) = Wreath.singleMap H _ i (f g) := by
  refine Wreath.ext ?_ rfl
  funext j
  change f (Pi.mulSingle (M := fun _ => G) i g j) =
    Pi.mulSingle (M := fun _ => H) i (f g) j
  by_cases e : j = i
  · rw [e, Pi.mulSingle_eq_same, Pi.mulSingle_eq_same]
  · rw [Pi.mulSingle_eq_of_ne e, Pi.mulSingle_eq_of_ne e, map_one]

private theorem installed {G L : Type} [Group G] [Group L] {k s d : ℕ}
    {R : Numbered k s G} {μ : G →* L} (H : Hint d R μ)
    (w : Tables.Question k G) (h : Small d w) :
    (H.letters w).map (forward R w) = (H.request w h).relations := by
  simp only [Hint.letters, Short.relations, Wreath.kerGenerators, productGenerators, Hint.request,
    Hint.top, Hint.cover, Hint.compress, List.map_flatMap, List.map_nil, List.append_nil,
    List.map_map]
  apply List.flatMap_congr
  intro i _
  erw [List.append_nil,List.map_map]
  apply List.map_congr_left
  intro g _
  exact one (R.equiv.toMonoidHom.prodMap (MonoidHom.id w.extra.group)) i (g,1)

variable {α : Type} {Γ : Context α} {k s d : α → ℕ}
    {G L : α → Type} [∀ j, Group (G j)] [∀ j, Group (L j)]
    {μ : ∀ j, G j →* L j}
    (R : ∀ j, Numbered (k j) (s j) (G j))
    (H : ∀ j, Hint (d j) (R j) (μ j)) (w : ∀ j, Tables.Question (k j) (G j))
    (h : ∀ j, Small (d j) (w j))

theorem hintList (g : ∀ j, List (G j))
    (hs : Num Γ s) (v : PermList Γ (fun j => (g j).map (R j).action)) :
    PermList Γ (fun j => (Hint.compress (R j) (g j)).map (R j).action.range.subtype) := by
  apply Word.congr (v.compressed hs)
  intro j
  have he : (Hint.compress (R j) (g j)).map (R j).action.range.subtype =
      (Fibers.compress (R j) (g j)).map (R j).action := by
    rw [Hint.compress, List.map_map]
    rfl
  dsimp only
  rw [he, Fibers.compress_map]

theorem hintLetters (sh : Shape Γ (fun j => (H j).request (w j) (h j)))
    (rel : PermList Γ (fun j => (H j).relations.map (R j).action)) :
    PermList Γ (fun j => (((H j).letters (w j)).map (forward (R j) (w j))).map
      ((H j).request (w j) (h j)).onSource) := by
  let r := fun j => (H j).request (w j) (h j)
  let q := fun j => (r j).q
  have gs := hintList R (fun j => (H j).relations) sh.top rel
  have step := (sh.liftFin q).leftLetters (α := Σ j, Fin (q j)) (r := fun v => r v.1)
    (i := Sigma.snd) (l := fun v => (r v.1).J.cover.relations)
    (Num.finIndex Γ q) (gs.liftFin q)
  have made := First.Atom.Strong.collectFin (m := q) (n := fun j => (r j).sourceDegree)
    (fun j => relationRows (r j)) sh.blocks step
  apply Word.congr made
  intro j
  dsimp only
  rw [installed (H j) (w j) (h j), relations_eq]

end GI.Quartic.Large.Linear.Jobs.VectorRAM.Endgame.Rebase
