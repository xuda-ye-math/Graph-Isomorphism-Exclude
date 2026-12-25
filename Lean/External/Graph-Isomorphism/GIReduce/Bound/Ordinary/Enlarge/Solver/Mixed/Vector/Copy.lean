module

public import GITheory.FPT.Ledger
public import GIReduce.Bound.Ordinary.Enlarge.Solver.Mixed.Edge
public import GIReduce.Bound.Height.Meeting.Edge

@[expose] public section

/-!
# One-copy and two-copy support accounting

One temporary duplication may precede a principal equation.
Its cover degree and the support budget each double once.
An individual slot still lies in a single original slot.
-/

noncomputable section

namespace GI.Faithful.Ordinary.Frame

open GI.Simple GI.Bound GI.Tasks GI.Height GI.Faithful.Linked

variable {d a e : ℕ} {j u : Internal d} {R : Frame j} {F : Frame u}
    {p : Monomial} {r : Tables.Rates} {c : Rules}

namespace Mixed

structure Source (R : Frame j) (F : Frame u) : Prop extends R.Entry F where
  slots : F.slotWidth ≤ R.slotWidth
  covers : u.degree ≤ 2*j.degree

namespace Source

theorem direct (R : Frame j) : Source R R :=
  ⟨R.direct_entry,le_rfl,Nat.le_mul_of_pos_left _ (by decide)⟩

theorem copy (R : Frame j) (z : GeneratorCoset R.Fiber) : Source R (R.originalFrame z) :=
  ⟨R.duplicate_entry z,R.paired_width _ R.bundled_start z,(two_mul _).symm.le⟩

variable {A s : ℕ} {y : State} (h : Source R F)
include h

theorem quota (hh : s ≤ 2 * F.taskMass) : s ≤ GI.CFSG.Scale.massGrowth * R.taskMass := by
  have := h.mass
  have := Nat.mul_le_mul_right R.taskMass GI.CFSG.Scale.massGrowth_ge
  omega

theorem principal (hs : 0 < s) (hd : y.topDomain ≤ F.degree)
    (hw : y.width ≤ s * F.slotWidth) (hm : s * y.mass ≤ 2 * F.taskMass)
    (hc : y.cover ≤ 4 * u.degree ∨ y.cover ≤ y.topDomain + y.volume) :
    Growth A (ordinary R) y := by
  have hb := h.quota hm
  have hw' := hw.trans (Nat.mul_le_mul_left _ h.slots)
  have ht := hd.trans h.degree
  have hp := (Nat.le_mul_of_pos_left y.mass hs).trans hb
  rcases hc with hc | hc
  · refine ⟨hp, (ht.trans ((ordinary R).domain_le A)).trans
      (Nat.le_mul_of_pos_left _ (by decide)),.inl ?_,.inl ?_⟩
    · apply (Nat.mul_le_mul_right _ hw').trans
      rw [Nat.mul_comm s R.slotWidth,Nat.mul_assoc]
      exact (Nat.mul_le_mul_left R.slotWidth hb).trans_eq (mul_left_comm _ _ _)
    · change y.cover ≤ GI.CFSG.Scale.massGrowth*j.degree
      have := h.covers
      have := Nat.mul_le_mul_right j.degree GI.CFSG.Scale.massGrowth_ge
      omega
  exact .principal hp ht hw' hb hc

end Source

end Mixed

end GI.Faithful.Ordinary.Frame
