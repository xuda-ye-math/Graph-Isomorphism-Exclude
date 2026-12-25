module

public import Isomorphism.LogSquared.ProjectionRAM.Generators
public import Isomorphism.First.Quartic.Projection.Inflation.Chief.Image

@[expose] public section

/-! # Map a complete pair coset to the bounded wreath domain -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.ProjectionRAM
open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.Quartic.Large.Linear GI.LogSquared.CoreRAM
variable {α : Type} {Γ : Formula.Context α} {d n : α → ℕ}
    {t : ∀ i, TopQuestion (d i)}

open GI.Faithful.Layer GI.Simple GI.Tables.Fixed
open GI.Enumeration.Inflation (orderPower)
open GI.RAM.QuarticProjection.SingleExponential.Chief (SectionData ready Case)
open GI.RAM.QuarticProjection.Inflation.Chief (View)
open GI.RAM.First.Affine.Chart
namespace Selected
variable {x : α → Case}
open GI.RAM.ShortRead
open GI.RAM.QuarticProjection.Inflation.Chief (outer generators)
namespace Shown
variable (main : GI.CFSG) (h : Shown Γ x) (hq : Num Γ (fun a => (x a).t.q))
include h hq

theorem column (g : ∀ a, (x a).t.Source)
    (hg : Scan.Table Γ (fun a => (x a).t.faithful (g a))) :
    Scan.Table Γ (fun a => (number main (x a)).action
      (Inflated.image (x a).t (action main (x a)) (g a))) := by
  let q := fun a => (x a).t.q
  let R := fun a => QuarticProjection.localNumber (x a).t
  have hl := GI.RAM.QuarticProjection.Listed.Anchor.local_table (α := Σ a, Fin (q a)) (fun z => R z.1)
    (fun z => g z.1) Sigma.snd (hq.liftFin q) (h.size.liftFin q)
    (Num.finIndex Γ q) (hg.liftFin q)
  have hs := (h.liftFin q).table main (fun z => (g z.1).base z.2) hl
  exact row_table (fun a => (locals main (x a)))
    (fun a => Inflated.image (x a).t (action main (x a)) (g a)) (h.count main) hq
    ⟨outer R g hq hg, hs⟩

theorem pair (g : ∀ a, (x a).t.Source × (x a).t.Source)
    (hg : Scan.Table Γ (fun a => Wreath.square (x a).t.faithful (g a))) :
    Scan.Table Γ (fun a => (Inflated.square (number main (x a))).action
      (((Inflated.image (x a).t (action main (x a))).prodMap
        (Inflated.image (x a).t (action main (x a)))) (g a))) := by
  have hm := hq.add (hq.mul (h.count main))
  obtain ⟨u,v⟩ := GI.RAM.QuarticProjection.Cyclic.blocks (u := fun a => (x a).t.faithful) g (hq.add (hq.mul h.size)) hg
  exact block_table hm hm (Shown.column main h hq (fun a => (g a).1) u)
    (Shown.column main h hq (fun a => (g a).2) v)

theorem mapped (c : ∀ a, GeneratorCoset ((x a).t.Source × (x a).t.Source))
    (hc : Word Γ (fun a => Pullback.coset (Wreath.square (x a).t.faithful) (c a))) :
    Word Γ (fun a => Pullback.coset
      ((Inflated.square (number main (x a))).action.comp
        ((Inflated.image (x a).t (action main (x a))).prodMap (Inflated.image (x a).t (action main (x a)))))
      (c a)) := by
  let l := fun a => (c a).generators
  let n := fun a => (l a).length
  let f := fun a => Wreath.square (x a).t.faithful
  have hm := hq.add (hq.mul h.size)
  obtain ⟨hs,hr⟩ := Pullback.parts f c (hm.add hm) hc
  have cnt := Atom.Probe.count (l := l) (f := fun a => f a) hs
  have letters := Atom.Probe.entries (l := l) (f := fun a => f a) hs (hm.add hm)
  have v := pair main (α := Σ a, Fin (n a)) (x := fun z => x z.1)
    (h.liftFin n) (hq.liftFin n)
    (fun z => (l z.1).get z.2) letters
  exact Word.append (Atom.Probe.mapTables (l := l) _ cnt v)
    (pair main h hq (fun a => (c a).rep) hr)

end Shown
end Selected

end GI.LogSquared.ProjectionRAM
end
