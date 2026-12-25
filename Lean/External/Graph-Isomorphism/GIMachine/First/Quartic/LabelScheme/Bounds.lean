module

public import GIMachine.First.Quartic.LabelScheme.Branch

@[expose] public section

/-!
# Bounds on keys, prefixes and the weighted size of a split

For a fixed split the number of letters is bisected. For a cluster
split the number of occupied clusters is bisected. The product of the
two squared cardinalities pays for either kind of framed left answer.
-/

namespace GI.RAM.First.Quartic.LabelScheme

open GI.Tables GI.Tables.Label First.Labels

variable {F : Basis}

theorem Basis.perms (F : Basis) (l : List F.H) (h : l.length ≤ F.k) :
    (Restriction.perms F.S.base l).length ≤ Atom.Probe.space F.s F.k := by
  apply Atom.Probe.list_size
  rw [List.length_map]
  exact h

theorem Job.key_bound (j : Job) : j.key.length ≤ j.base.room := by
  have hl := j.base.perms _ j.part.actors
  have hr := j.base.perms _ j.part.common
  have ha := roster_bound j.part.A
  simp only [key,Piece.wire,Piece.data,Restriction.names,Basis.wire,Basis.room,
    pair_length,List.length_append,Codec.nat_length]
  split <;> omega

theorem Job.point_bound (j : Job) (hs : j.part.A.card = 1)
    (he : j.answer = pointWord (Subset.Domain.single j.part.A hs).val) :
    j.answer.length ≤ j.base.room := by
  have ht := (Subset.Domain.single j.part.A hs).isLt
  rw [he,pointWord,List.length_append,Codec.nat_length,Codec.nat_length,Basis.room]
  omega

namespace Piece

variable (x : Piece F)

theorem group_bound (b : Cut x.A) :
    (x.groupTag b).length ≤ 2 * Atom.Probe.space F.s F.k + 3 := by
  have h := F.perms _ ((x.z.common.intermediate_length F.S F.ρ b.part
    x.z.actors).trans F.compressed)
  rw [groupTag,List.length_append,Codec.nat_length,frame_length,Restriction.groupData]
  omega

theorem refine_bound {X : Type} [DecidableEq X] {τ : RightAction F.H X} {v : X} {c : ℕ}
    (hc : Capped x.z.actors τ v c) (hl : c ≤ F.U) :
    (x.refineTag hc).length ≤ 10 * Atom.Probe.space F.s F.k + 8 := by
  let e := x.z.refinement F.S hc
  have hp := F.perms e.lower.gens ((hc.stabilize_length F.S).trans F.compressed)
  have hq := F.perms e.upper.gens ((x.z.common.join_length F.S _).trans F.compressed)
  have hr := F.perms e.reps (hc.length.trans (hl.trans F.search))
  change (if 2 ≤ e.reps.length then Codec.nat.put 2 ++ frame (Restriction.refineData F.S.base e)
    else []).length ≤ _
  split
  · rw [List.length_append,Codec.nat_length,frame_length,Restriction.refineData,
      pair_length,pair_length]
    omega
  · exact Nat.zero_le _

theorem tag_bound (b : Cut x.A) (t : Bits) (ht : t.length ≤ 10 * Atom.Probe.space F.s F.k + 8) :
    (t ++ x.groupTag b).length + 1 ≤ F.room := by
  have := x.group_bound b
  rw [List.length_append,Basis.room]
  omega

theorem occupied_pos : 1 ≤ x.occupied.card := by
  obtain ⟨a,ha⟩ := Finset.card_pos.mp x.ha
  exact Finset.card_pos.mpr ⟨_,Finset.mem_image_of_mem F.P.parent ha⟩

theorem mass_pos : 1 ≤ x.A.card ^ 2 * x.occupied.card ^ 2 :=
  Nat.mul_pos (Nat.pow_pos x.ha) (Nat.pow_pos x.occupied_pos)

private theorem halves {a : ℕ} (ha : 2 ≤ a) : 2*(a - a/2)^2 + (a/2)^2 ≤ a^2 := by
  let q := a/2
  have hq : 1 ≤ q := by unfold q; omega
  change 2*(a-q)^2 + q^2 ≤ a^2
  rcases show a = 2*q ∨ a = 2*q+1 by unfold q; omega with he|he
  · rw [show a-q=q by omega,he]
    nlinarith
  · rw [show a-q=q+1 by omega,he]
    nlinarith [Nat.mul_le_mul hq hq]

private theorem weight {a b c x y z : ℕ} (h : 2*a^2 + b^2 ≤ c^2)
    (hx : x ≤ z) (hy : y ≤ z) :
    2 * (a^2 * x^2) + b^2 * y^2 ≤ c^2 * z^2 := by
  rw [← Nat.mul_assoc]
  apply le_trans _ (Nat.mul_le_mul_right (z^2) h)
  rw [Nat.add_mul]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hx _))
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hy _))

theorem fixed_weight (h : 2 ≤ x.A.card) :
    let b := x.fixedCut h
    2 * ((x.A \ b.part).card^2 * ((x.A \ b.part).image F.P.parent).card^2) +
      b.part.card^2 * (b.part.image F.P.parent).card^2 ≤ x.A.card^2 * x.occupied.card^2 := by
  let b := x.fixedCut h
  apply weight _ (Finset.card_le_card (Finset.image_subset_image Finset.sdiff_subset))
    (Finset.card_le_card (Finset.image_subset_image b.sub))
  unfold fixedCut
  rw [Cut.half_last,Cut.half_first]
  exact halves h

theorem cluster_weight (h : 2 ≤ x.occupied.card) :
    let b := (x.clusterCut h).lift F.P
    2 * ((x.A \ b.part).card^2 * ((x.A \ b.part).image F.P.parent).card^2) +
      b.part.card^2 * (b.part.image F.P.parent).card^2 ≤ x.A.card^2 * x.occupied.card^2 := by
  let j := x.clusterCut h
  let b := j.lift F.P
  dsimp only
  rw [Nat.mul_comm ((x.A \ b.part).card ^ 2),Nat.mul_comm (b.part.card^2),
    Nat.mul_comm (x.A.card^2)]
  apply weight _ (Finset.card_le_card Finset.sdiff_subset) (Finset.card_le_card b.sub)
  change 2 * ((x.A \ j.liftPart F.P).image F.P.parent).card^2 +
    ((j.liftPart F.P).image F.P.parent).card^2 ≤ x.occupied.card^2
  rw [j.image_last,j.image_first]
  change 2 * (x.occupied \ (x.clusterCut h).part).card^2 + (x.clusterCut h).part.card^2 ≤ _
  unfold clusterCut
  rw [Cut.half_last,Cut.half_first]
  exact halves h

end Piece

end GI.RAM.First.Quartic.LabelScheme
