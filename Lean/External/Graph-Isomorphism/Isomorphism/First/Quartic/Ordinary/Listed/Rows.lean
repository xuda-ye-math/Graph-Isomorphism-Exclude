module

public import Isomorphism.First.Quartic.First.Linear.Engine.Basic
public import Isomorphism.First.Alternative.Short.Read.Fields
public import GIMachine.First.Atom.Probe.Tables

@[expose] public section

/-!
# Paired generator rows of an ordinary return

A row is a pair of permutations of the base points. Its number of
unary fields determines the next row even when no bit length is
supplied. The representative follows the entire counted list.
-/

namespace GI.Quartic.Large.Linear.Engine.Pairs

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.ShortRead GI.Faithful

abbrev Item (x : Sample) := x.t.Source × x.t.Source

def row (x : Sample) := (Codec.permutation x.j.degree).pair (Codec.permutation x.j.degree)

def pair (x : Sample) (g : Item x) := (row x).put (x.twin g)

def body (x : Sample) (a : GeneratorCoset (Item x)) :=
  (row x).list.put (a.generators.map x.twin) ++ pair x a.rep

theorem fixed (x : Sample) : Fixed (row x) (x.j.degree+1+(x.j.degree+1)) :=
  (Fixed.permutation _).pair (Fixed.permutation _)

variable {α : Type} {Γ : Context α} (x : α → Sample)

theorem split (g : ∀ i, Item (x i)) (hn : Num Γ (fun i => (x i).j.degree))
    (hg : Word Γ (fun i => pair (x i) (g i))) :
    Scan.Table Γ (fun i => (x i).base (g i).1) ∧
    Scan.Table Γ (fun i => (x i).base (g i).2) :=
  Fixed.one (fun i => Codec.permutation (x i).j.degree) (fun _ => Fixed.permutation _)
    (hn.add (Num.const Γ 1)) (x := fun i => (x i).base (g i).1)
    (tail := fun i => (Codec.permutation (x i).j.degree).put ((x i).base (g i).2)) hg

theorem read (a : ∀ i, GeneratorCoset (Item (x i))) (hn : Num Γ (fun i => (x i).j.degree))
    (ha : Word Γ (fun i => body (x i) (a i))) :
    Num Γ (fun i => (a i).generators.length) ∧
    Word (Γ.bindFin fun i => (a i).generators.length)
      (fun z => pair (x z.1) ((a z.1).generators.get z.2)) ∧
    Word Γ (fun i => pair (x i) (a i).rep) := by
  let l := fun i => (a i).generators.map (x i).twin
  let n := fun i => (a i).generators.length
  let e := fun z : Σ i, Fin (n i) =>
    (⟨z.1,z.2.cast (List.length_map (x z.1).twin).symm⟩ : Σ i, Fin (l i).length)
  have h := hn.add (Num.const Γ 1)
  obtain ⟨gs,r⟩ := Fixed.counted (fun i => row (x i)) (fun i => fixed (x i)) (h.add h)
    (xs := l) (tail := fun i => pair (x i) (a i).rep) ha
  have len : Num Γ (fun i => (l i).length) := gs.headField.congr (fun _ => field_zero _ _)
  have rows := Fixed.entries (fun i => row (x i)) (fun i => fixed (x i)) (h.add h)
    (xs := l) gs
  refine ⟨len.congr (fun _ => List.length_map _),?_,r⟩
  apply (rows.pull e id (Δ := Γ.bindFin n) (fun _ _ => rfl)).congr
  intro z
  simp [e,pair,l]

theorem write (a : ∀ i, GeneratorCoset (Item (x i)))
    (hl : Num Γ (fun i => (a i).generators.length))
    (hg : Word (Γ.bindFin fun i => (a i).generators.length)
      (fun z => pair (x z.1) ((a z.1).generators.get z.2)))
    (hr : Word Γ (fun i => pair (x i) (a i).rep)) :
    Word Γ (fun i => body (x i) (a i)) := by
  have gs := Restrict.flatMap_word (l := fun i => (a i).generators)
    (f := fun i => pair (x i)) hl hg
  apply ((hl.put.append gs).append hr).congr
  intro i
  simp only [body,Codec.list,List.length_map,List.flatMap_map]
  rfl

end GI.Quartic.Large.Linear.Engine.Pairs
