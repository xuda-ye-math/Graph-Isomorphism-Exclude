module

public import GIReduce.Bound.Ordinary.TopPrincipal.Batch
public import GIReduce.Vector.Affine.Induced.Power

@[expose] public section

/-!
# Structural charges for the composed restriction

Count the candidate words of each transversal round. The rectangular
batch pays for the vector packets, reading the generators and testing
the samples of each cell. A separate term covers every triple in every
rectangle test. Permutation and linear algebra operations are treated
as the same structural services as in the affine solver.
-/

namespace GI.Vector.Affine.Frame

open GI.Faithful GI.Tables GI.Position.Batches

variable {p d s a R : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d}

namespace Restriction

variable [DecidableEq P] (C : N.Restriction)

def trials : ℕ → ℕ
  | 0 => 0
  | n+1 =>
    let _ := C.equality
    trials n + (Sift.expand N.gens
      (Sift.stages (cosets C.embed.range) (QuotientGroup.mk 1) N.gens n)).length

theorem trials_bound (k : ℕ) :
    C.trials k ≤ k * (C.reps.length * (1+2*N.gens.length)) := by
  let _ := C.equality
  let _ := Fintype.ofFinite C.Label
  induction k with
  | zero => rw [trials,zero_mul]
  | succ n ih =>
    simp only [trials]
    rw [Nat.succ_mul,Sift.expand_length,← Sift.reached_card]
    refine Nat.add_le_add ih (Nat.mul_le_mul_right _ ?_)
    rw [C.rows,Subgroup.index_eq_card,Nat.card_eq_fintype_card]
    exact Finset.card_le_univ _

theorem sample_length (M : C.Grid) (i j : C.Row) :
    (Linked.samples (C.entries M i j)).length ≤ Fintype.card P ^ 2 + 1 := by
  cases he : C.entries M i j with
  | none => exact Nat.zero_le _
  | some b =>
    rw [Linked.samples,List.length_cons,List.length_map]
    have h := (C.liftCell i j (M (i,j))).short b he
    rw [Nat.card_eq_fintype_card,← sq] at h
    exact Nat.succ_le_succ h

def gridCharge (s : ℕ) :=
  let l := Fintype.card P ^ 2 + 1
  N.dimension * (C.reps.length * (1+2*N.gens.length)) + C.pairs.length *
    ((VectorPair.packetLimit d s + C.child.gens.length) + (l + l)) +
    C.reps.length ^ 4 * l ^ 3

theorem gridCharge_bound (h : N.Bounds s) :
    C.gridCharge s ≤ projectedCap d s ^ 64 := by
  have hx : s ≤ projectedCap d s := Nat.le_mul_of_pos_left _ (Scales.mk d).F_pos
  have hs := h.large
  have h₂ : 2 ≤ projectedCap d s := by omega
  have h₁ := Size.one (by omega : 1 ≤ projectedCap d s)
  have hd : d ≤ projectedCap d s := by
    have h' : d+1 ≤ (Scales.mk d).F := (Binary.succ_le_pow _).trans (Scales.mk d).W_le_F
    exact (Nat.le_of_succ_le h').trans
      (Nat.le_mul_of_pos_right _ ((by decide : 0 < 16).trans_le hs))
  have hw := Nat.pow_le_pow_left hx 6
  have hm := h.dimension.trans hw
  have hr := C.bound.trans hm
  have hg := h.gens.trans (Nat.pow_le_pow_left hx _)
  have htr := Size.mul hm (Size.mul hr (Size.plus h₂ h₁ (Size.mul (Size.one h₂) hg)))
  have hv := Size.mul (Size.one h₂) (Size.header h₂ hw (by decide : 1 ≤ 1) (Size.one hd))
  have ha := C.area.trans ((Nat.pow_le_pow_left hm 2).trans_eq (pow_mul _ 6 2).symm)
  have hl := Size.plus h₂
    ((Nat.pow_le_pow_left (h.degree.trans hw) 2).trans_eq (pow_mul _ 6 2).symm) h₁
  have hc := Size.mul ha (Size.plus h₂ (Size.plus h₂ hv
    ((C.bounds h).gens.trans (Nat.pow_le_pow_left hx _))) (Size.plus h₂ hl hl))
  have ht := Size.mul ((Nat.pow_le_pow_left hr 4).trans_eq (pow_mul _ 6 4).symm)
    ((Nat.pow_le_pow_left hl 3).trans_eq (pow_mul _ _ 3).symm)
  exact Size.plus h₂ (Size.plus h₂ htr hc) ht

end Restriction

def Tally.charge {n m : ℕ} {α : Type 1} (t : Tally d n m α) :=
  t.scans + t.rounds + t.steps + t.listed

theorem tally_charge [DecidableEq P] (h : N.Bounds s)
    (t : Tally d (Fintype.card P) (N.dimension * N.dimension ^ 2) (N.Chain a R)) :
    t.charge ≤ projectedCap d s ^ Price.buildPower := by
  have hr := t.length.trans (Nat.mul_le_mul_right _ t.bound)
  have he : N.Envelope N.bits s := h.toEnvelope
    ((Nat.le_succ _).trans ((Binary.succ_le_pow _).trans
      (Nat.pow_le_pow_left (by omega) _)))
  refine le_trans ?_ (Price.build he)
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add t.bound hr)
    (t.work.trans (Nat.mul_le_mul_right _ hr))) (t.limit.trans (Nat.mul_le_mul_right _ t.bound))

end GI.Vector.Affine.Frame
