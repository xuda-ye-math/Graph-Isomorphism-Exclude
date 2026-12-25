module

public import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Label.Scheme.Branch

@[expose] public section

/-!
# Reading a recursive work item

The fixed flag, local threshold, orbit-search bound and shared layer
are packed with the active roster and two ordered generator lists.
-/

noncomputable section

namespace GI.Quartic.TableRAM.Primitive.Labelled.Plan

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.RAM.First.Quartic GI.RAM.First.Quartic.LabelScheme
open GI.Tables GI.Tables.Label GI.Tables.Fixed
open GI.Faithful (Numbered)
open GI.RAM.First.Labels

variable {α : Type} {Γ : Context α} {F : α → FrameInfo} {x : ∀ i, Parcel (F i)}

structure SharedData (Γ : Context α) (F : α → FrameInfo) : Prop where
  wire : Word Γ (fun i => (F i).wire)
  threshold : Num Γ (fun i => (F i).threshold)
  limit : Num Γ (fun i => (F i).U)
  points : Actions Γ (fun i => (F i).S.base) (fun i => (F i).ρ)
  clusters : Actions Γ (fun i => (F i).S.base) (fun i => (F i).σ)
  parents : Parents Γ (fun i => (F i).P.parent)

theorem SharedData.read (h : Word Γ (fun i => (F i).wire)) : SharedData Γ F := by
  obtain ⟨ht,hu⟩ := readNat h
  obtain ⟨hw,hf⟩ := readNat hu
  obtain ⟨hs,hu⟩ := readNat hf
  obtain ⟨hn,hv⟩ := readNat hu
  obtain ⟨hm,hx⟩ := readNat hv
  obtain ⟨hp,hc⟩ := readPair hx
  obtain ⟨ha,hb⟩ := readPair hc
  exact ⟨h,ht,hw,⟨hs,hn,ha⟩,⟨hs,hm,hb⟩,hp⟩

structure PieceData (Γ : Context α) {F : α → FrameInfo} (x : ∀ i, Parcel (F i)) : Prop where
  seen : SharedData Γ F
  active : SetWord Γ (fun i => (x i).A)
  actors : Gen Γ (fun i => (F i).S.base) (fun i => (x i).z.actors.gens)
  common : Gen Γ (fun i => (F i).S.base) (fun i => (x i).z.common.gens)

namespace PieceData

theorem read {b : α → Bool} (h : Word Γ (fun i => (x i).wire (b i))) :
    PieceData Γ x ∧ Num Γ (fun i => bit (b i = true)) := by
  obtain ⟨hf,hr⟩ := readNat h
  obtain ⟨hw,hd⟩ := readPair hr
  obtain ⟨ha,hn⟩ := readPair hd
  obtain ⟨hl,hc⟩ := readPair hn
  refine ⟨⟨SharedData.read hw,ha,hl,hc⟩,hf.congr ?_⟩
  intro i
  split
  · exact (bit_true ‹_›).symm
  · exact (bit_false ‹_›).symm

theorem key (h : PieceData Γ x) (b : Bool) : Word Γ (fun i => (x i).wire b) :=
  (Num.const Γ (if b then 1 else 0)).put.append (writePair h.seen.wire
    (writePair h.active (writePair h.actors h.common)))

theorem reindex {β : Type} (h : PieceData Γ x) (e : β → α) :
    PieceData (Γ.reindex e) (fun i => x (e i)) :=
  ⟨SharedData.read (h.seen.wire.reindex e),h.active.reindex e,
    h.actors.pull e id (fun _ _ => rfl),h.common.pull e id (fun _ _ => rfl)⟩

theorem occupied (h : PieceData Γ x) : SetWord Γ (fun i => (x i).occupied) :=
  h.active.parent h.seen.points.degree h.seen.clusters.degree h.seen.parents

theorem localTest (h : PieceData Γ x) :
    Num Γ (fun i => bit ((x i).occupied.card ≤ 1)) := by
  apply (bit_isZero (h.occupied.card.sub (Num.const _ 1))).congr
  intro i
  rw [Nat.sub_eq_zero_iff_le]

theorem pointTest (h : PieceData Γ x) :
    Num Γ (fun i => bit ((x i).A.card ≤ (F i).threshold)) := by
  apply (bit_isZero (h.active.card.sub h.seen.threshold)).congr
  intro i
  rw [Nat.sub_eq_zero_iff_le]

variable {b : ∀ i, Cut (x i).A} (h : PieceData Γ x)
    (hb : SetWord Γ (fun i => (b i).part))
    (hp : ∀ i, Preserves (F i).ρ (x i).M (b i).part)

include h hb

theorem restricted :
    Gen Γ (fun i => (F i).S.base) (fun i =>
      ((x i).z.common.restrict (F i).S (F i).ρ (b i).part).gens) :=
  h.seen.points.restrict h.common hb

theorem intermediate :
    Gen Γ (fun i => (F i).S.base) (fun i =>
      ((x i).z.common.intermediate (F i).S (F i).ρ (b i).part (x i).z.actors).gens) :=
  Gen.join (restricted h hb) h.actors h.seen.points.size

theorem groupTag : Word Γ (fun i => (x i).groupTag (b i)) := by
  have w : Word Γ (fun i => Restriction.groupData (F i).S.base
      ((x i).z.common.intermediate (F i).S (F i).ρ (b i).part (x i).z.actors)) :=
    intermediate h hb
  exact (Num.const Γ 1).put.append (w.length.put.append w)

include hp

theorem low : PieceData Γ (fun i => (x i).low (b i) (hp i)) :=
  ⟨h.seen,SetWord.diff h.seen.points.degree h.active hb,h.actors,restricted h hb⟩

theorem high : PieceData Γ (fun i => (x i).high (b i) (hp i)) :=
  ⟨h.seen,hb,intermediate h hb,h.common⟩

end PieceData


end GI.Quartic.TableRAM.Primitive.Labelled.Plan

