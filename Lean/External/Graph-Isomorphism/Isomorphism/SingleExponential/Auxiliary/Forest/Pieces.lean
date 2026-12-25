module

public import Isomorphism.SingleExponential.Auxiliary.Forest.Select
public import GIReduce.Auxiliary.SingleExponential.Forest.OutputOrder

@[expose] public section

/-!
# Listing the independent domains

List the area of each top vertex. Both membership and coverage are
unchanged by repetitions. Add every uncovered singleton, and emit
each mask once by filtering the ordered mask list.
-/

noncomputable section
namespace GI.RAM.Auxiliary.SingleExponential.Adaptive.ForestRAM

open Formula First First.Image First.Quartic.Inflation Affine.Mixed
open GI.Auxiliary.SingleExponential.Recursion GI.Auxiliary.SingleExponential
open First.Quartic.LabelScheme TreeWire

private theorem piece_iff {q : Instance} {x : Frame Forest.history q}
    (R : Forest.Crown x) (r : Finset q.X) :
    r ∈ R.pieces ↔ r ∈ (leaders x).map R.area ∨
      r.card = 1 ∧ Disjoint r (Finset.univ.biUnion R.area) := by
  have he : (Finset.univ.image R.area).biUnion id = Finset.univ.biUnion R.area := by
    ext a
    simp [Finset.mem_biUnion]
  simp only [Forest.Tree.Crown.pieces,Forest.Tree.Crown.areas,Forest.Tree.Crown.unused,
    Finset.mem_union,Finset.mem_image,Finset.mem_univ,true_and,List.mem_map,
    leaders,Forest.Order.full,he]
  apply or_congr_right
  rw [Finset.card_eq_one]
  constructor
  · rintro ⟨a,ha,rfl⟩
    exact ⟨⟨a,rfl⟩,Finset.disjoint_singleton_left.mpr (Finset.mem_compl.mp ha)⟩
  rintro ⟨⟨a,rfl⟩,ha⟩
  exact ⟨a,Finset.mem_compl.mpr (Finset.disjoint_singleton_left.mp ha),rfl⟩

namespace Input

variable {α : Type} {Γ : Context α} {q : α → Instance}
    {x : ∀ i, Frame Forest.history (q i)} (v : Input Γ x)
    (R : ∀ i, Forest.Crown (x i))
include v

theorem areas : Cover.Roster Γ (fun i => board (q i))
    (fun i => (leaders (x i)).map (R i).area) := by
  let n := fun i => (leaders (x i)).length
  have h := Family.typed v.tops
  exact Archive.map (fun i => leaders (x i)) (fun i => (R i).area) (Archive.Visible.count h)
    ((v.liftFin n).area (fun z => R z.1) (fun z => (leaders (x z.1)).get z.2)
      (Archive.Visible.entries h))

theorem covered : Cover.Shown Γ (fun i => board (q i))
    (fun i => Finset.univ.biUnion (R i).area) := by
  apply collect q _ _ v.degree (fun i => leaders (x i)) _
    (fun _ u => iff_of_true (Forest.Order.full _ _ u) (Finset.mem_univ _))
  apply Word.congr (v.areas R)
  intro i
  simp only [List.map_map]
  rfl

theorem pieces : Family Γ q (fun i => (R i).pieces) := by
  let l := fun i => Forest.allMasks (q i)
  let n := fun i => (l i).length
  let p := fun z : Σ i, Fin (n i) => q z.1
  let r := fun z : Σ i, Fin (n i) => (l z.1).get z.2
  have hr : Cover.Shown (Γ.bindFin n) (fun z => board (p z)) r :=
    Archive.Visible.entries v.masks
  have hit := inList p _ (Archive.Visible.liftFin (v.areas R) n) r hr
  have free := disjoint p r (fun z => Finset.univ.biUnion (R z.1).area) hr ((v.covered R).liftFin n)
  have one := bit_eq_num (Cover.Shown.card hr) (Num.const _ 1)
  exact Family.make v.degree v.budget ((either hit (bit_and one free)).congr
    fun _ => congrArg bit (propext (piece_iff _ _).symm))

end Input
end GI.RAM.Auxiliary.SingleExponential.Adaptive.ForestRAM
