module

public import Isomorphism.First.Alternative.Short.Number.Lists

@[expose] public section

/-!
# Ambient generators for one wreath action

The output lists the base letters at a block and then all the swaps
from that same block. Every identity and every repeated entry is
retained until the faithful request is compressed.
-/

namespace GI.RAM.QuarticProjection.Inflation.Chief

open GI.Faithful Formula First First.Image

variable {α : Type} {Γ : Context α} {d s q : α → ℕ}
    {G : α → Type} [∀ a, Group (G a)]
    (R : ∀ a, Numbered (d a) (s a) (G a)) (hs : Num Γ s) (hq : Num Γ q)
    (i : ∀ a, Fin (q a)) (hi : Num Γ (fun a => (i a).val))

include hs hq hi in
theorem single (g : ∀ a, G a) (hg : Scan.Table Γ (fun a => (R a).action (g a))) :
    Scan.Table Γ (fun a => Blocks.number (R a) (q a) (Wreath.singleMap _ _ (i a) (g a))) := by
  have hf := (Word.field (Word.lift hg) ((Num.index Γ).add (Num.const _ 1))).sub
    (Num.const _ 1)
  apply (Blocks.localRow_word (f := fun a => Scan.value ((R a).action (g a))) hs hq hi hf).congr
  exact fun a => Blocks.localRow_eq (R a) (i a) (g a) _ (Scan.value_eq _)

include hs hq hi in
theorem swap (j : ∀ a, Fin (q a)) (hj : Num Γ (fun a => (j a).val)) :
    Scan.Table Γ (fun a => Blocks.number (R a) (q a)
      (Wreath.blockMap _ _ (Equiv.swap (i a) (j a)))) := by
  apply (Blocks.emit_word (o := fun a => Blocks.swap (i a).val (j a).val)
    (b := fun _ _ => id) hs hq (Blocks.swap_num hi.lift hj.lift (Num.index Γ))
    (Num.index Γ.bind)).congr
  exact fun a => Blocks.swapRow_eq (R a) (i a) (j a)

variable (hg : PermList Γ (fun a => (R a).gens.map (R a).action))

include hs hq hg

set_option maxHeartbeats 800000 in
theorem row (i : ∀ a, Fin (q a)) (hi : Num Γ (fun a => (i a).val)) :
    PermList Γ (fun a =>
      ((R a).gens.map fun x => Blocks.number (R a) (q a) (Wreath.singleMap _ _ (i a) x)) ++
      (List.finRange (q a)).map fun j => Blocks.number (R a) (q a)
        (Wreath.blockMap _ _ (Equiv.swap (i a) j))) := by
  let l := fun a => (R a).gens
  let f := fun a => ⇑(R a).action
  let m := fun a => (l a).length
  have letters := single (α := Σ a, Fin (m a)) (fun z => R z.1)
    (hs.liftFin m) (hq.liftFin m) (fun z => i z.1) (hi.liftFin m)
    (fun z => (l z.1).get z.2) (Atom.Probe.entries (l := l) (f := f) hg hs)
  have swaps := swap (α := Σ a, Fin (q a)) (fun z => R z.1)
    (hs.liftFin q) (hq.liftFin q) (fun z => i z.1) (hi.liftFin q)
    Sigma.snd (Num.finIndex Γ q)
  exact (Atom.Probe.mapTables (l := l) _ (Atom.Probe.count (l := l) (f := f) hg) letters).append
    (ShortRead.finTables _ hq swaps)

theorem generators :
    PermList Γ (fun a => (Wreath.generators (q a) (R a).gens).map
      (Blocks.number (R a) (q a))) := by
  let f := fun a (j : Fin (q a)) =>
    ((R a).gens.map fun x => Blocks.number (R a) (q a) (Wreath.singleMap _ _ j x)) ++
    (List.finRange (q a)).map fun k =>
      Blocks.number (R a) (q a) (Wreath.blockMap _ _ (Equiv.swap j k))
  have rows := row (α := Σ a, Fin (q a)) (fun z => R z.1)
    (hs.liftFin q) (hq.liftFin q) (hg.liftFin q) Sigma.snd (Num.finIndex Γ q)
  apply Word.congr (Atom.Strong.collectFin (m := q) (n := fun a => q a + q a*s a) f hq rows)
  intro a
  simp only [Wreath.generators,List.map_flatMap,List.map_append,List.map_map,Function.comp_def,f]

end GI.RAM.QuarticProjection.Inflation.Chief
