module

public import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Label.Scheme.Data

@[expose] public section

/-!
# Ordered representatives and conditional refinement tags

The physical search receives the transmitted upper bound. Equality
with the ordered mathematical representatives follows from saturation.
-/

noncomputable section

namespace GI.Quartic.TableRAM.Primitive.Labelled.Plan

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.RAM.First.Quartic GI.RAM.First.Quartic.LabelScheme
open GI.Tables GI.Tables.Label GI.Tables.Fixed
open GI.Faithful (Numbered)
open GI.RAM.First.Labels

namespace PieceData

variable {α : Type} {Γ : Context α} {F : α → FrameInfo} {x : ∀ i, Parcel (F i)}
open Affine.Chart

variable {X : α → Type} [∀ i, DecidableEq (X i)]
    {τ : ∀ i, RightAction (F i).H (X i)} {v : ∀ i, X i} {c : α → ℕ}

omit [∀ i, DecidableEq (X i)] in
private theorem chooseTag {w : α → Bits} {l : α → ℕ} (hw : Word Γ w) (hl : Num Γ l) :
    Word Γ (fun i => if 2 ≤ l i then Codec.nat.put 2 ++ frame (w i) else []) := by
  apply (Word.iteEq ((Num.const Γ 2).sub hl) (Num.const Γ 0)
    ((Num.const Γ 2).put.append (hw.length.put.append hw)) (Word.const Γ [])).congr
  intro i
  simp only [Nat.sub_eq_zero_iff_le,frame]

set_option maxHeartbeats 400000 in
theorem refinement (h : PieceData Γ x)
    (hc : ∀ i, Capped (x i).z.actors (τ i) (v i) (c i))
    (hu : ∀ i, c i ≤ (F i).U)
    (ht : ∀ i, (x i).T ⊓ (F i).ρ.atPoints (x i).A ≤ (τ i).stabilizer (v i))
    (hm : Seed.Matches Γ τ v (fun i => (F i).S.base.action)) :
    PieceData Γ (fun i => (x i).stabilize (hc i) (ht i)) ∧
    Word Γ (fun i => (x i).refineTag (hc i)) := by
  have hs := h.seen.points.size
  have reps := Search.reps (S := fun i => (F i).S)
    (a := fun i => (x i).z.actors) hc hu hm hs h.seen.limit h.actors
  have lower := Search.stabilize (S := fun i => (F i).S)
    (a := fun i => (x i).z.actors) hc hu hm hs h.seen.limit h.actors
  have upper := Gen.join (S := fun i => (F i).S) (a := fun i => (x i).z.common)
    (b := fun i => (hc i).stabilize (F i).S) h.common lower hs
  have w := writePair lower (writePair upper reps)
  exact ⟨⟨h.seen,h.active,lower,h.common⟩,chooseTag w reps.length⟩

theorem localSearch (h : PieceData Γ x) (hc : ∀ i, (x i).occupied.card ≤ 1)
    (ht : ∀ i, ¬(x i).A.card ≤ (F i).threshold) :
    PieceData Γ (fun i => (x i).localPart (hc i) (ht i)) ∧
    Word Γ (fun i => (x i).refineTag ((x i).tupleCap (hc i) (ht i))) := by
  apply h.refinement (fun i => (x i).tupleCap (hc i) (ht i)) (fun i => (F i).tuples)
    (fun i => by rw [tuple_fixed]; exact inf_le_right)
  exact h.seen.points.tuple h.active

theorem pointSearch (h : PieceData Γ x) (hc : ∀ i, (x i).occupied.card ≤ 1)
    (ha : ∀ i, 2 ≤ (x i).A.card) (ht : ∀ i, (x i).A.card ≤ (F i).threshold) :
    PieceData Γ (fun i => (x i).pointPart (ha i)) ∧
    Word Γ (fun i => (x i).refineTag ((x i).pointCap (ha i))) ∧
    SetWord Γ (fun i => ((x i).fixedCut (ha i)).part) := by
  have cut := SetWord.half h.seen.points.degree h.active ha
  have p := h.refinement (fun i => (x i).pointCap (ha i))
    (fun i => (x i).pointLimit (hc i) (ht i))
    (fun i => preserves_of_fixed (inf_le_right.trans
      ((F i).ρ.atPoints_anti ((x i).fixedCut (ha i)).sub))) (h.seen.points.subset cut)
  exact ⟨p.1,p.2,cut⟩

theorem clusterSearch (h : PieceData Γ x) (hc : ∀ i, 2 ≤ (x i).occupied.card) :
    PieceData Γ (fun i => (x i).clusterPart (hc i)) ∧
    Word Γ (fun i => (x i).refineTag ((x i).clusterCap (hc i))) ∧
    SetWord Γ (fun i => (((x i).clusterCut (hc i)).lift (F i).P).part) := by
  have cut := SetWord.half h.seen.clusters.degree h.occupied hc
  have p := h.refinement (fun i => (x i).clusterCap (hc i)) (fun i => (x i).clusterLimit)
    (fun i => stabilizes_image (F i).P ((x i).clusterCut (hc i)).sub)
    (h.seen.clusters.subset cut)
  exact ⟨p.1,p.2,h.active.restrict h.seen.points.degree h.seen.parents cut⟩

end PieceData

end GI.Quartic.TableRAM.Primitive.Labelled.Plan

