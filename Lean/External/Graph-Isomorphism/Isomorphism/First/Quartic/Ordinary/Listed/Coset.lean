module

public import Isomorphism.First.Quartic.Ordinary.Listed.Rows
public import Isomorphism.First.Quartic.Ordinary.Pairs.Base
public import Isomorphism.First.Quartic.Projection.Inflation.Listed.Graph

@[expose] public section

/-!
# Converting a correlated coset to one block permutation per element

Both coordinates are numbered on their full single-block domains
before the two tables are joined. The reverse direction reads those
blocks separately and removes the block point in each one.
-/

namespace GI.Quartic.Large.Linear.Engine.Pairs

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.ShortRead GI.Faithful

abbrev action (x : Sample) := Wreath.square x.t.faithful

variable {α : Type} {Γ : Context α} (x : α → Sample)

theorem element (g : ∀ i, Item (x i)) (hn : Num Γ (fun i => (x i).j.degree)) :
    Word Γ (fun i => pair (x i) (g i)) ↔ Scan.Table Γ (fun i => action (x i) (g i)) := by
  have h := points x hn
  constructor
  · intro hg
    obtain ⟨l,r⟩ := split x g hn hg
    exact block_table h h (toFull x (fun i => (g i).1) hn l)
      (toFull x (fun i => (g i).2) hn r)
  intro hg
  obtain ⟨l,r⟩ := QuarticProjection.Cyclic.blocks (u := fun i => (x i).t.faithful) g h hg
  exact Word.append (toBase x (fun i => (g i).1) hn l) (toBase x (fun i => (g i).2) hn r)

theorem coset (a : ∀ i, GeneratorCoset (Item (x i))) (hn : Num Γ (fun i => (x i).j.degree)) :
    Word Γ (fun i => body (x i) (a i)) ↔
    Word Γ (fun i => Pullback.coset (action (x i)) (a i)) := by
  let l := fun i => (a i).generators
  have row := element (fun z : Σ i, Fin (l i).length => x z.1)
    (fun z => (l z.1).get z.2) (hn.liftFin (fun i => (l i).length))
  have rep := element x (fun i => (a i).rep) hn
  constructor
  · intro ha
    obtain ⟨len,gens,r⟩ := read x a hn ha
    exact Word.append (Atom.Probe.mapTables (l := l) (fun i => action (x i)) len
      (row.mp gens)) (rep.mp r)
  intro ha
  have hp := points x hn
  obtain ⟨gs,r⟩ := Pullback.parts (fun i => action (x i)) a (hp.add hp) ha
  have n := Atom.Probe.count (l := l) (f := fun i => action (x i)) gs
  have h := Atom.Probe.entries (l := l) (f := fun i => action (x i)) gs (hp.add hp)
  exact write x a n (row.mpr h) (rep.mpr r)

end GI.Quartic.Large.Linear.Engine.Pairs
