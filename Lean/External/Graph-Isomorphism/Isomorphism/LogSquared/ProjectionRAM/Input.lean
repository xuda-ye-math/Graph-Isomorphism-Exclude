module

public import GIReduce.Bound.LogSquared.Listed.All
public import Isomorphism.First.Quartic.Projection.Inflation.Chief.Generators
public import Isomorphism.First.Quartic.Projection.Number
public import Isomorphism.First.Quartic.First.Linear.Engine.Basic
public import Isomorphism.LogSquared.CoreRAM.Expand

@[expose] public section

/-! # Numbering the full kernel of a folded projection -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.ProjectionRAM
open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.Quartic.Large.Linear GI.LogSquared.CoreRAM
variable {α : Type} {Γ : Formula.Context α} {d n : α → ℕ}
    {t : ∀ i, TopQuestion (d i)}

open GI.RAM.QuarticProjection

theorem letters {s q : α → ℕ} {G : α → Type} [∀ a, Group (G a)]
    (R : ∀ a, Numbered (d a) (s a) (G a)) (hs : Num Γ s) (hq : Num Γ q)
    (l : ∀ a, List (G a)) (hg : PermList Γ (fun a => (l a).map (R a).action))
    (i : ∀ a, Fin (q a)) (hi : Num Γ (fun a => (i a).val)) :
    PermList Γ (fun a => (l a).map fun x =>
      Blocks.number (R a) (q a) (Wreath.singleMap _ _ (i a) x)) := by
  let f := fun a => ⇑(R a).action
  let m := fun a => (l a).length
  have localLetter := Inflation.Chief.single (α := Σ a, Fin (m a)) (fun z => R z.1)
    (hs.liftFin m) (hq.liftFin m) (fun z => i z.1) (hi.liftFin m)
    (fun z => (l z.1).get z.2) (Atom.Probe.entries (l := l) (f := f) hg hs)
  exact Atom.Probe.mapTables (l := l) _ (Atom.Probe.count (l := l) (f := f) hg) localLetter

theorem denominator (p : ShortRead.Packet Γ (fun a => (t a).packet)) :
    PermList Γ (fun a => (Listed.rels (t a)).map (t a).faithful) := by
  let q := fun a => (t a).q
  let f := fun a (i : Fin (q a)) => (t a).J.cover.relations.map fun x =>
    (t a).faithful (Wreath.singleMap _ _ i x)
  have rows := letters (α := Σ a, Fin (q a)) (fun z => localNumber (t z.1))
    (p.degree.liftFin q) (p.blocks.liftFin q) (fun z => (t z.1).J.cover.relations)
    (p.rels.liftFin q) Sigma.snd (Num.finIndex Γ q)
  apply Word.congr (Atom.Strong.collectFin (m := q) (n := fun a => (t a).points) f p.blocks rows)
  intro a
  simp only [Listed.rels,Wreath.kerGenerators,List.map_flatMap,List.map_map,Function.comp_def,f,q]

def raw {D : ℕ} (z : TopQuestion D) : Payload :=
  ⟨z.points,(Listed.model z).gens.map z.faithful,(Listed.rels z).map z.faithful,
    z.left.project z.faithful,z.right.project z.faithful⟩

theorem raw_word (p : ShortRead.Packet Γ (fun a => (t a).packet)) :
    Word Γ (fun a => (raw (t a)).encode) := by
  have g := Inflation.Chief.generators (fun i => localNumber (t i)) p.degree p.blocks p.gens
  have l := numbered (t := t) p (fun i => (t i).left) p.left
  have r := numbered (t := t) p (fun i => (t i).right) p.right
  exact (p.blocks.add (p.blocks.mul p.degree)).put.append
    (Word.append g (Word.append (denominator (t := t) p)
      ((Word.append l.gens l.rep).append (Word.append r.gens r.rep))))

theorem payload (p : ShortRead.Packet Γ (fun a => (t a).packet)) :
    Word Γ (fun a => (Listed.folded (t a)).payload.encode) := by
  apply (FourLists.fields (fun a => raw (t a)) (raw_word (t := t) p)).congr
  exact fun a => congrArg Payload.encode
    (FourLists.internal (Listed.model (t a)) _ _ (Listed.ker (t a)) (t a).classBound
      _ _ (t a).left_full (t a).right_full)

end GI.LogSquared.ProjectionRAM
end
