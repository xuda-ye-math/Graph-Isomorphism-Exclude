module

public import Isomorphism.First.Quartic.Projection.Inflation.Chief.Base
public import GIMachine.First.Quartic.Projection.Listed.Anchor.Coordinates
public import GIMachine.First.Quartic.Projection.Cyclic.Matches
public import Isomorphism.First.Alternative.Short.Pullback.Coset

@[expose] public section

/-!
# Rewriting the paired permutations on a smaller wreath domain

Each base entry is read at its destination, with the original outer
permutation unchanged. This transformation only uses the supplied
permutation. In particular the pair need not be a word in any
particular generating list.
-/

namespace GI.RAM.QuarticProjection.Inflation.Chief

open GI.Faithful Formula First First.Image ShortRead
open GI.Quartic.Inflation (action)

theorem outer {α : Type} {Γ : Context α} {s d q : α → ℕ}
    {G : α → Type} [∀ a, Group (G a)] (R : ∀ a, Numbered (d a) (s a) (G a))
    (g : ∀ a, Wreath (G a) (Fin (q a))) (hq : Num Γ q)
    (hg : Scan.Table Γ (fun a => Blocks.number (R a) (q a) (g a))) :
    Scan.Table Γ (fun a => (g a).outer) := by
  apply Scan.table hq
  apply ((hg.liftFin q).apply (j := fun z => Blocks.top (s z.1) z.2) (Num.finIndex Γ q)).congr
  rintro ⟨a,i⟩
  rw [Blocks.number_top,Blocks.top_val]

open GI.Faithful.Layer

variable {α : Type} {Γ : Context α} {d : α → ℕ} {t : ∀ a, TopQuestion (d a)}
    {B U : ∀ a, Slice (t a).J} (w : ∀ a, PerfectStep (B a) (U a))
    (h : Known Γ w) (hq : Num Γ (fun a => (t a).q))

include h hq

theorem column (g : ∀ a, (t a).Source)
    (hg : Scan.Table Γ (fun a => (t a).faithful (g a))) :
    Scan.Table Γ (fun a => (GI.Quartic.Inflation.number (t a) (w a)).action
      (Inflated.image (t a) (action (w a)) (g a))) := by
  let q := fun a => (t a).q
  let R := fun a => QuarticProjection.localNumber (t a)
  have hl := Listed.Anchor.local_table (α := Σ a, Fin (q a)) (fun z => R z.1)
    (fun z => g z.1) Sigma.snd (hq.liftFin q) (h.size.liftFin q)
    (Num.finIndex Γ q) (hg.liftFin q)
  have hs := (h.liftFin q).table (fun z => (g z.1).base z.2) hl
  exact row_table (fun a => locals (w a))
    (fun a => Inflated.image (t a) (action (w a)) (g a)) h.count hq
    ⟨outer R g hq hg, hs⟩

theorem pair (g : ∀ a, (t a).Source × (t a).Source)
    (hg : Scan.Table Γ (fun a => Wreath.square (t a).faithful (g a))) :
    Scan.Table Γ (fun a => (Inflated.square (GI.Quartic.Inflation.number (t a) (w a))).action
      (((Inflated.image (t a) (action (w a))).prodMap
        (Inflated.image (t a) (action (w a)))) (g a))) := by
  have hm := hq.add (hq.mul h.count)
  obtain ⟨u,v⟩ := Cyclic.blocks (u := fun a => (t a).faithful) g (hq.add (hq.mul h.size)) hg
  exact block_table hm hm (column (t := t) w h hq (fun a => (g a).1) u)
    (column (t := t) w h hq (fun a => (g a).2) v)

theorem mapped (c : ∀ a, GeneratorCoset ((t a).Source × (t a).Source))
    (hc : Word Γ (fun a => Pullback.coset (Wreath.square (t a).faithful) (c a))) :
    Word Γ (fun a => Pullback.coset
      ((Inflated.square (GI.Quartic.Inflation.number (t a) (w a))).action.comp
        ((Inflated.image (t a) (action (w a))).prodMap (Inflated.image (t a) (action (w a)))))
      (c a)) := by
  let l := fun a => (c a).generators
  let n := fun a => (l a).length
  let f := fun a => Wreath.square (t a).faithful
  have hm := hq.add (hq.mul h.size)
  obtain ⟨hs,hr⟩ := Pullback.parts f c (hm.add hm) hc
  have cnt := Atom.Probe.count (l := l) (f := fun a => f a) hs
  have letters := Atom.Probe.entries (l := l) (f := fun a => f a) hs (hm.add hm)
  have v := pair (α := Σ a, Fin (n a)) (t := fun z => t z.1)
    (w := fun z => w z.1) (h.liftFin n) (hq.liftFin n)
    (fun z => (l z.1).get z.2) letters
  exact Word.append (Atom.Probe.mapTables (l := l) _ cnt v)
    (pair (t := t) w h hq (fun a => (c a).rep) hr)

end GI.RAM.QuarticProjection.Inflation.Chief
