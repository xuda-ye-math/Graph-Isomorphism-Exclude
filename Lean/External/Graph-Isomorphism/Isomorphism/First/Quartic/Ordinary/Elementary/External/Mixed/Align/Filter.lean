module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Cut.Branches
public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Span.Cyclic
public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Span.Aligned

@[expose] public section

/-!
# Enumerating all eligible generators with multiplicities
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.Cut

open Formula Image GI.Position.Batches GI.Position.Batches.Mixed
open GI.RAM.First.Quartic.Inflation.Affine.Mixed.Prime
open GI.RAM.First.Quartic.Inflation.Affine.Mixed.Cover


open GI.FiniteAlgebra
open GI.Position.Batches
open GI.Faithful (Perm)

section

variable {α : Type} {Γ : Formula.Context α} {n : α → ℕ}
    {S : α → Type} {f : ∀ i, S i → Perm (n i)} {l : ∀ i, List (S i)}

theorem tableFilter (p : ∀ i, S i → Bool)
    (hn : Num Γ n) (hl : PermList Γ (fun i => (l i).map (f i)))
    (hp : Num (Γ.bindFin fun i => (l i).length)
      (fun z => bit (p z.1 ((l z.1).get z.2) = true))) :
    PermList Γ (fun i => ((l i).filter (p i)).map (f i)) := by
  have w : Archive.Visible Γ (fun i g => (Codec.permutation _).put (f i g)) l :=
    Archive.visible (Atom.Probe.count (l := l) (f := f) hl) (Atom.Probe.entries (l := l) (f := f) hl hn)
  have m := w.filter p hp
  exact Atom.Probe.mapTables (l := fun i => (l i).filter (p i)) f m.count m.entries

end

namespace Batch

variable (b : Batch)

abbrev family := b.x.N.A.batchFamily b.x.N.η b.roll b.x.N.D b.x.N.hc b.x.B.t b.x.a.C.covers
abbrev U := b.family.space b.x.N.x b.I
abbrev source := b.family.source b.x.N.x b.I
abbrev eligible := b.family.Eligible b.x.N.x b.I
abbrev perm := b.x.amb.comp b.eligible.subtype
abbrev E := b.x.N.R.corrections b.x.N.D b.x.B.e b.x.N.a b.x.b b.x.N.x b.I
abbrev rs := b.x.N.R.cyclic b.I b.x.N.D b.x.b b.x.N.x
abbrev ts (j : b.x.I) := b.x.N.R.cyclic (b.roll.atRow j) b.x.N.D b.x.b b.x.N.y
abbrev fixed (g : b.x.N.A.ambient) := Span.adjust b.x b.rs b.rs g
abbrev ok (g : b.M) := (b.fixed g.val).isSome

theorem spans : rowSpan (ZMod b.x.B.p) b.rs = b.U :=
  (b.x.N.R.cyclic_spec b.I b.x.N.D b.x.b b.x.N.x).2.2

abbrev gs : List b.eligible :=
  b.x.N.D.listEligible b.x.B.e b.x.N.a b.x.b b.rs b.ys b.spans

theorem filter : b.gs.map b.perm = (b.ys.filter b.ok).map b.f := by
  unfold gs GI.Position.Batches.Context.listEligible GI.Position.Batches.Context.select
  rw [List.map_pmap]
  exact List.pmap_eq_map (f := ⇑b.f) _

end Batch

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.Cut

