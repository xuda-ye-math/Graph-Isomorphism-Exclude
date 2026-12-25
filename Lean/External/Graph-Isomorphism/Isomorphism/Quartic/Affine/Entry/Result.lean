module

public import Isomorphism.First.Quartic.Ordinary.Affine.Step
public import Isomorphism.Quartic.Affine.Entry.Pair
public import Isomorphism.Quartic.Affine.Entry.Site

@[expose] public section

/-!
# Compiling an ordinary entry and restoring its clipped reply

Use the two visible slices and the compacted coset to evaluate the
chart on the original spanning handles. Retain the paired source for
the active call. Shift the affine answer on the right by the stored
representative and convert back to the single-block pair format.
-/

namespace GI.Quartic.Large.Linear.Engine

open GI.RAM GI.RAM.Formula GI.RAM.ShortRead GI.Faithful GI.Faithful.Ordinary
open GI.RAM.First.Quartic.Inflation.Solvable (shift)
open scoped IsMulCommutative GI.Faithful.Layer.Slice

namespace Affine

open GI.Position.Equalizer

/-- The two membership tests agree on all inputs, hence compaction
keeps exactly the same generator occurrences in either representation. -/
theorem compact_input (x : Sample) (p : GeneratorCoset (Pairs.Item x)) :
    input x ⟨some p,1⟩ = compact x.t.pairDomain.member p := by
  exact congrArg (fun test => compact test p)
    ((model x).member_eq x.t.pairDomain.member x.t.pairDomain.member_iff)

variable {α : Type} {Γ : Context α} {x : α → Sample}

theorem compacted {phase : Phase} (hx : Given Γ x phase) (p : ∀ i, GeneratorCoset (Pairs.Item (x i)))
    (hp : AtPairs Γ x (fun i => ⟨some (p i),1⟩)) :
    Word Γ (fun i => Pullback.coset (Pairs.action (x i))
      (compact (x i).t.pairDomain.member (p i))) := by
  apply (argument (z := fun i => ⟨some (p i),1⟩) hx hp).congr
  intro i
  exact congrArg (Pullback.coset (Pairs.action (x i))) (compact_input (x i) (p i))

end Affine

namespace EntryData

variable {α : Type} {Γ : Context α} {x : α → Sample} {B U : ∀ i, (x i).Slice}
    [v : ∀ i, (B i).VectorLayer (U i)]

theorem build {phase : Phase} (hx : Given Γ x phase) (hb : At Γ x B) (hu : At Γ x U)
    (e : ∀ i, Elementary.Entry (j := (x i).j) (hd := (x i).hd) (B i) (U i))
    (hp : Word Γ (fun i => Pullback.coset (Pairs.action (x i)) (e i).pair)) :
    EntryData Γ x (B := B) (U := U) e := by
  let p := fun i => (e i).pair
  have n := Pairs.points x hx.n
  obtain ⟨hg,hr⟩ := Pullback.parts (fun i => Wreath.square (x i).t.faithful) p (n.add n) hp
  refine ⟨?_,Pairs.pairBits x p hx.n hp,?_⟩
  · have w := (Affine.chart hx hb hu v).input_word (p := p)
      (fun i => (e i).above) (fun i => (e i).site) hg hr
    exact w.congr (fun i => site_packet (x i) (e i))
  intro r hw
  apply (Pairs.convert x _ hx.n).mpr
  exact shift (fun i => Wreath.square (x i).t.faithful)
    (fun i => (listGroup (p i).generators).subtype) (fun i => (p i).rep)
    (fun i => (r i).data) (n.add n) hr
    (hw.congr (fun i => site_reply (x i) (e i) (r i)))

end EntryData

theorem entriesAt (phase : Phase) : EntriesAt phase := by
  intro α Γ x B U v p hx hb hu above hp agree
  exact EntryData.build hx hb hu _ (Affine.compacted hx p hp)

theorem entries : Entries := entriesAt .whole

end GI.Quartic.Large.Linear.Engine
