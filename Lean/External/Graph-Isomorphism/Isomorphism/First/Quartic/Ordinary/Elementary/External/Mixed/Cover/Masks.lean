module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Cover.Board

@[expose] public section

/-!
# Set comparison, cardinality and union in the listed numbering
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.Cover

open Formula Image GI.Position.Equalizer GI.RAM.QuarticProjection
open GI.RAM.First.Quartic.LabelScheme GI.Tables

variable {α : Type} {Γ : Context α} {A : α → Board} {I J : ∀ i, Finset (A i).X}

namespace Shown

variable (h : Shown Γ A I)
include h

theorem size : Num Γ (fun i => (A i).n) :=
  h.length.congr fun i => (A i).length _

theorem slots : SetWord Γ (fun i => (A i).image (I i)) :=
  Listed.Spread.decode h

theorem card : Num Γ (fun i => (I i).card) :=
  (slots h).card.congr fun _ => Finset.card_map _

theorem bits : Num (Γ.bindFin fun i => (A i).n)
    (fun z => bit (z.2 ∈ (A z.1).image (I z.1))) :=
  ((slots h).liftFin (fun i => (A i).n)).mem (fun z => z.2) (Num.finIndex Γ (fun i => (A i).n))

theorem equal (g : Shown Γ A J) : Num Γ (fun i => bit (I i = J i)) := by
  have t := GI.RAM.First.Affine.Chart.Letters.equivalent (bits h) (bits g)
  exact (bit_forall (size h) (q := fun i j => j ∈ (A i).image (I i) ↔
    j ∈ (A i).image (J i)) t).congr fun i => congrArg bit (propext ((A i).ext_iff _ _).symm)

theorem union (g : Shown Γ A J) : Shown Γ A (fun i => I i ∪ J i) := by
  apply Listed.Spread.encode (size h)
  apply SetWord.make (size h)
  apply (bit_not (bit_and (bit_not (bits h)) (bit_not (bits g)))).congr
  intro z
  rw [Board.union,Finset.mem_union,← not_or,not_not]

end Shown

theorem dedup {l : ∀ i, List (Finset (A i).X)} (h : Roster Γ A l) :
    Roster Γ A (fun i => (l i).dedup) := by
  let n := fun i => (l i).length
  let m := fun z : Σ i, Fin (n i) => n z.1
  apply Archive.Visible.dedup h
  have h₁ := (Archive.Visible.entries h).liftFin m
  have h₂ := Archive.Visible.entries (Archive.Visible.liftFin h n)
  exact Shown.equal (Γ := (Γ.bindFin n).bindFin m) (A := fun z => A z.1.1)
    (I := fun z => (l z.1.1).get z.1.2) (J := fun z => (l z.1.1).get z.2)
    h₁ h₂
end GI.RAM.First.Quartic.Inflation.Affine.Mixed.Cover

