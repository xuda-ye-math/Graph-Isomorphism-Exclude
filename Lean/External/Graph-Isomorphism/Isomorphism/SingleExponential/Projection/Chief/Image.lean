module

public import Isomorphism.SingleExponential.Projection.Chief.Base
public import Isomorphism.First.Quartic.Projection.Inflation.Chief.Image

@[expose] public section

/-!
# The diagonal domain on paired wreath permutations

Each input has its original outer permutation. Its action on each
block uses the selected representation of the chief factor.
-/

namespace GI.RAM.QuarticProjection.SingleExponential.Chief.Known

open GI.Faithful Formula First First.Image ShortRead

open GI.RAM.QuarticProjection.Inflation.Chief (outer)

variable {α : Type} {Γ : Context α} {x : α → Case}
    (h : Known Γ x) (hq : Num Γ (fun a => (x a).t.q))

include h hq

theorem column (g : ∀ a, (x a).t.Source)
    (hg : Scan.Table Γ (fun a => (x a).t.faithful (g a))) :
    Scan.Table Γ (fun a => (x a).number.action
      (Inflated.image (x a).t (x a).action (g a))) := by
  let q := fun a => (x a).t.q
  let R := fun a => QuarticProjection.localNumber (x a).t
  have hl := Listed.Anchor.local_table (α := Σ a, Fin (q a)) (fun z => R z.1)
    (fun z => g z.1) Sigma.snd (hq.liftFin q) (h.size.liftFin q)
    (Num.finIndex Γ q) (hg.liftFin q)
  have hs := (h.liftFin q).table (fun z => (g z.1).base z.2) hl
  exact row_table (fun a => (x a).locals)
    (fun a => Inflated.image (x a).t (x a).action (g a)) h.count hq
    ⟨outer R g hq hg, hs⟩

theorem pair (g : ∀ a, (x a).t.Source × (x a).t.Source)
    (hg : Scan.Table Γ (fun a => Wreath.square (x a).t.faithful (g a))) :
    Scan.Table Γ (fun a => (Inflated.square (x a).number).action
      (((Inflated.image (x a).t (x a).action).prodMap
        (Inflated.image (x a).t (x a).action)) (g a))) := by
  have hm := hq.add (hq.mul h.count)
  obtain ⟨u,v⟩ := Cyclic.blocks (u := fun a => (x a).t.faithful) g (hq.add (hq.mul h.size)) hg
  exact block_table hm hm (column h hq (fun a => (g a).1) u)
    (column h hq (fun a => (g a).2) v)

theorem mapped (c : ∀ a, GeneratorCoset ((x a).t.Source × (x a).t.Source))
    (hc : Word Γ (fun a => Pullback.coset (Wreath.square (x a).t.faithful) (c a))) :
    Word Γ (fun a => Pullback.coset
      ((Inflated.square (x a).number).action.comp
        ((Inflated.image (x a).t (x a).action).prodMap (Inflated.image (x a).t (x a).action)))
      (c a)) := by
  let l := fun a => (c a).generators
  let n := fun a => (l a).length
  let f := fun a => Wreath.square (x a).t.faithful
  have hm := hq.add (hq.mul h.size)
  obtain ⟨hs,hr⟩ := Pullback.parts f c (hm.add hm) hc
  have cnt := Atom.Probe.count (l := l) (f := fun a => f a) hs
  have letters := Atom.Probe.entries (l := l) (f := fun a => f a) hs (hm.add hm)
  have v := pair (α := Σ a, Fin (n a)) (x := fun z => x z.1)
    (h.liftFin n) (hq.liftFin n)
    (fun z => (l z.1).get z.2) letters
  exact Word.append (Atom.Probe.mapTables (l := l) _ cnt v)
    (pair h hq (fun a => (c a).rep) hr)

end GI.RAM.QuarticProjection.SingleExponential.Chief.Known
