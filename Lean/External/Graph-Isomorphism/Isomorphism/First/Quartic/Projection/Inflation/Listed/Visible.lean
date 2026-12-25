module

public import Isomorphism.First.Quartic.Projection.Inflation.Listed.Compare
public import Isomorphism.First.Quartic.Projection.Inflation.Listed.Read
public import Isomorphism.First.Quartic.Projection.Listed.Visible

@[expose] public section

/-!
# Each singleton is an actual marked-point test

The outer permutation is read from the first block. At a singleton
the membership test in the lower quotient compares the two images
of the distinguished identity mark.
-/

namespace GI.RAM.QuarticProjection.Inflation.Marked.Request

open GI.Faithful Formula First Listed.Anchor

theorem custom : Listed.Custom ports M L := by
  refine ⟨degree.add degree,parsed.2.2.blocks,⟨_,parsed.1,cap⟩,
    Listed.Spread.visible M (fun x => outer x.t x.B x.U x.hu) parsed.2.2.blocks,?_⟩
  intro β Δ e inc i p hi hp
  let t := fun b => (e b).t
  let B := fun b => (e b).B
  let U := fun b => (e b).U
  let hu := fun b => (e b).hu
  let : ∀ b, Fintype (points (t b) (B b) (U b) (hu b)) :=
    fun b => finite (t b) (B b) (U b) (hu b)
  let : ∀ b, DecidableEq (points (t b) (B b) (U b) (hu b)) :=
    fun b => equality (t b) (B b) (U b) (hu b)
  let R := fun b => marks (t b) (B b) (U b) (hu b)
  exact Cyclic.single (Y := fun b => points (t b) (B b) (U b) (hu b))
    (fun b => (R b).action) (fun b => (R b).anchor (i b,1))
    (fun b => action (t b) (B b) (U b) (hu b)) p
    ((degree.add degree).weaken inc) (visible.weaken inc)
    (Listed.Anchor.slice t B U hu i (parsed.2.2.blocks.weaken inc)
      (parsed.2.2.degree.weaken inc) hi (Word.weaken fields.2.1 inc)) hp

end GI.RAM.QuarticProjection.Inflation.Marked.Request
