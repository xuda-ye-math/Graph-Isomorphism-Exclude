module

public import GIE.Vectors.Simple
public import GIE.Backend.Array
public import GIE.Backend.Shift
public import GIMachine.Quartic.Affine.Induced.Route

@[expose] public section

/-! # Reading the parent representation and its two vectors -/

noncomputable section
namespace GIE.Vectors.Simple

open GI GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.RAM.First.Labels
open GI.LogSquared.Wide.Wire.LeafPlay Machine

def input (q : Simple) := Codec.nat.put q.root.d ++ pair q.root.packet
  (pair (Elimination.row q.root.N.coords.tests q.source)
    (Elimination.row q.root.N.coords.tests q.target))

variable {α : Type} {Γ : Context α} {z : α → Simple}

structure Read (Γ : Context α) (z : α → Simple) : Prop where
  degree : Num Γ (fun i => (z i).root.d)
  data : Affine.Data Γ (M := fun i => (z i).root.N)
    (fun i => (z i).root.act) (fun i => Affine.Principal.zeroJob (z i).root.N)
  source : Word Γ (fun i => Elimination.row (z i).root.N.coords.tests (z i).source)
  target : Word Γ (fun i => Elimination.row (z i).root.N.coords.tests (z i).target)

theorem read (h : Word Γ (fun i => (z i).input)) : Read Γ z := by
  obtain ⟨hd,w⟩ := readNat h
  obtain ⟨hx,v⟩ := readPair w
  obtain ⟨hs,ht⟩ := readPair v
  exact ⟨hd,Affine.Data.read hx,hs,ht⟩

namespace Read

variable (h : Read Γ z)
include h

theorem write : Word Γ (fun i => (z i).input) :=
  h.degree.put.append (writePair h.data.write (writePair h.source h.target))

theorem path : Affine.Principal.Recorded Γ (M := fun i => (z i).root.N)
    (fun i => (z i).root.act) (fun i => (z i).root.last) :=
  Root.data (z := fun i => (z i).root) h.data.write

theorem count : Num Γ (fun i => (z i).atSize) :=
  Affine.Induced.count h.data (fun i => (z i).root.view) h.path

theorem header (main : GI.CFSG) {l : ℕ} (L : Backend.Leaves l Slots.exponent) :
    Word Γ (fun i => (z i).group.tableHeader ((z i).grid main L)) := by
  refine Acting.tableHeader_word (fun i => (z i).group) (fun i => (z i).grid main L)
    (Acting.header_word (fun i => (z i).group) h.degree h.data.degree h.data.perms)
    h.count ?_
  let g := fun i => (z i).root.N.gens
  let n := fun i => (g i).length
  have b := Atom.Probe.entries (l := g) (f := fun i => (z i).root.act)
    h.data.perms h.data.degree
  have a := Affine.Induced.outer (h.data.liftFin n)
    (fun t => (z t.1).root.view) (h.path.liftFin n) (fun t => (g t.1).get t.2) b
  exact Atom.Probe.mapTables (l := g) (fun i => (z i).root.last.outer.toPerm)
    (h.data.perms.count.congr (fun i => List.length_map _)) a

end Read

end GIE.Vectors.Simple
