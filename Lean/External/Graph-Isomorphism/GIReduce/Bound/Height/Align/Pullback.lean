module

public import GIReduce.Bound.Height.Pair.Request
public import GIReduce.Table.One.Pair

@[expose] public section

/-!
# Pulling the second upper reply back to the constrained coset

The two-copy quotient map need not be surjective onto the entire
product. The intersection of its two images is still contained in
its range. Separate lifts followed by projection onto the first
coordinate retain every element of the original constrained coset
whose two entries coincide modulo the new denominator.
-/

namespace GI.Faithful.Ordinary.Frame

open GI.Faithful.Layer GI.Tables

private theorem projected_enlargements {G H : Type} [Group G] [Group H] (f : G →* H)
    (k : List G) (hk : listGroup k = f.ker) (a b c : GeneratorCoset G)
    (h : c.solutions = (Adjust.enlarge k a).solutions ∩ (Adjust.enlarge k b).solutions) :
    (c.project f).solutions = (a.project f).solutions ∩ (b.project f).solutions := by
  rw [GeneratorCoset.project_correct,h,Adjust.enlarge_exact f k hk,Adjust.enlarge_exact f k hk,
    ← Set.preimage_inter]
  apply Set.image_preimage_eq_of_subset
  rw [GeneratorCoset.project_correct]
  exact Set.inter_subset_left.trans (Set.image_subset_range _ _)

variable {d : ℕ} {j : Internal d} (F : Frame j) (L : Slice j.base)
    (hl : j.cover.denominator ≤ L.group) (hk : L.group ≤ F.kernel)
    (z : GeneratorCoset F.Fiber)

def constrained (z : GeneratorCoset F.Fiber) : Set F.Fiber :=
  {p | p ∈ z.solutions ∧ F.fiberLeft p * (F.fiberRight p)⁻¹ ∈ L.group}

theorem constrained_eq :
    (MonoidHom.fst _ _) '' pairedSet (F.pairedMap L) z.solutions F.diagonalCoset.solutions =
      F.constrained L z := by
  ext p
  constructor
  · rintro ⟨⟨a,b⟩,⟨ha,hb,he⟩,rfl⟩
    exact ⟨ha,(F.diagonal_image L _).mp ⟨b,hb,he.symm⟩⟩
  rintro ⟨ha,hb⟩
  obtain ⟨b,hb,he⟩ := (F.diagonal_image L p).mpr hb
  exact ⟨(p,b),⟨ha,hb,he.symm⟩,rfl⟩

def pullPair (hk : L.group ≤ F.kernel) (z y : GeneratorCoset F.Fiber) :=
  (Adjust.liftPair (F.pairedRels L hk) z F.diagonalCoset (RightAction.ofPerm F.fiberAction)
    (List.finRange (j.degree+j.degree)) y).project (MonoidHom.fst _ _)

theorem pullPair_exact (y : GeneratorCoset F.Fiber) (hy : y.solutions = F.pairedTarget L z) :
    (F.pullPair L hk z y).solutions = F.constrained L z := by
  have hp := projected_enlargements (F.pairedMap L) _ (F.pairedRels_eq L hk) z F.diagonalCoset y
    (hy.trans (F.pairedTarget_eq L hk z).symm)
  rw [pullPair,GeneratorCoset.project_correct,Adjust.liftPair_exact (F.pairedMap L) _
    (F.pairedRels_eq L hk) z F.diagonalCoset _ _
    (by rw [RightAction.toPerm_ofPerm]; exact F.fiber_faithful)
    List.mem_finRange _ hp,F.constrained_eq]

def pullReply (r : (F.pairedRequest L hl hk z).Reply) : Answer F.Fiber :=
  Tables.shrink F.numberedFiber
    ((Tables.shrink F.numberedFiber (F.pairedRecover r)).map (F.pullPair L hk z))

theorem pullReply_compact (r : (F.pairedRequest L hl hk z).Reply) :
    Tables.Compact (j.degree+j.degree) (F.pullReply L hl hk z r) :=
  Tables.shrink_compact _ _

theorem pullReply_exact (r : (F.pairedRequest L hl hk z).Reply)
    (hr : (F.pairedRequest L hl hk z).Good r) :
    (GeneratorCoset.interpret (F.pullReply L hl hk z r)).solutions = F.constrained L z := by
  have hp := (Tables.shrink_exact F.numberedFiber (F.pairedRecover r)).trans
    (F.paired_exact L hl hk z r hr)
  rw [pullReply,Tables.shrink_exact]
  cases he : Tables.shrink F.numberedFiber (F.pairedRecover r) with
  | none =>
    rw [he] at hp
    change (∅ : Set F.Fiber) = F.pairedTarget L z at hp
    apply Eq.symm
    apply Set.eq_empty_of_forall_notMem
    intro p h
    exact (show p ∈ (∅ : Set F.Fiber) from hp.symm ▸
      (show p ∈ F.pairedTarget L z from ⟨⟨p,h.1,rfl⟩,h.2⟩))
  | some y =>
    rw [he] at hp
    exact F.pullPair_exact L hk z y hp

end GI.Faithful.Ordinary.Frame
