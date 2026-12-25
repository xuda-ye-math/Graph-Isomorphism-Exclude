module

public import GIReduce.Vector.Execution.Cost
public import GITheory.Bound.Layers.Orbit

@[expose] public section

/-!
# Full batch enumeration at the sum of local widths

A supported element is determined by a local tuple and a permutation.
The ordered list used by the ordinary cell is unchanged when its orbit
scan stops at any upper bound on the order of the supported group.
-/

noncomputable section

namespace GI.Position.Batches.Mixed

open GI.Selection BudgetTest

theorem enumerate_eq {S : Type} [Group S] [DecidableEq S] [Finite S]
    (us : List S) {k m : ℕ} (hk : Nat.card S ≤ k) (hm : Nat.card S ≤ m) :
    enumerate us k = enumerate us m := by
  let := Fintype.ofFinite S
  have h : (Sift.orbitReps (regular S) 1 us).length ≤ Nat.card S :=
    enumerate_length _ _
  exact (Sift.stages_eq_orbitReps _ _ _ (h.trans hk)).trans
    (Sift.stages_eq_orbitReps _ _ _ (h.trans hm)).symm

namespace Layout

variable {G X ι : Type} [Group G] [Finite G] [Fintype X] [DecidableEq X] [DecidableEq ι]
    (A : Layout G X ι) (B : Finset X)

theorem batch_width (w : X → ℕ) (h : ∀ i, Nat.card (A.locals (A.color i)) ≤ 2^w i) :
    Nat.card (A.batch B) ≤ 2^(∑ i ∈ B, w i) * B.card.factorial := by
  refine (Nat.card_le_card_of_injective _ (A.coordinates_injective B)).trans ?_
  rw [Nat.card_prod,Nat.card_pi,Nat.card_perm,Nat.card_eq_fintype_card,Fintype.card_coe]
  exact Nat.mul_le_mul_right _ (A.localProduct_le B w h)

end Layout

namespace Presentation

variable {G X ι P L : Type} [Group G] [Finite G] [Group L] [Fintype X]
    [DecidableEq X] [DecidableEq ι] [DecidableEq G] [Fintype P] [DecidableEq P]
    {A : Layout G X ι} {η : L →* A.ambient} {t : ℕ} (R : Presentation A η P t)
    (B : Finset X)

theorem elements_eq {k : ℕ} (hk : Nat.card (A.batch B) ≤ k) :
    let := A.ambientEq
    R.elements B = enumerate (R.batchList B) k := by
  let := A.ambientEq
  exact enumerate_eq _ (A.batch_size B t R.sizes) hk

theorem elements_order : (R.elements B).length ≤ Nat.card (A.batch B) :=
  let := A.ambientEq
  enumerate_length _ _

end Presentation

namespace Vector.Enumeration

def extra (s : Scales) := 24 * letterFactor * (s.d*s.r)
def test (s : Scales) := vectorConstant*s.r^4
def volumeLog (s : Scales) (t : ℕ) := 2*(s.d+t)+t^2 + extra s
def rowLog (D : ℕ) (s : Scales) (t : ℕ) :=
  Selection.rowLog D s.d t (test s + extra s)
def frameLog (D : ℕ) (s : Scales) (t : ℕ) :=
  workLog D s.d t (test s + extra s)

variable {G P ι F : Type} {t : ℕ} [Group G] [DecidableEq ι] [Field F]
    {W : Plan ι t} (z : State.{0} G P F W) (B : Finset z.N.X) (hb : B ∈ z.p.points)

include hb

theorem count : B.card ≤ letterFactor * W.s.d := by
  apply letters_le _ (le_trans (by decide) W.hd) W.scale
  exact (z.row_size hb).trans (Nat.add_le_add_right
    (z.seed_spec.2.trans (Nat.mul_le_mul_left 2 (target_le (le_trans (by decide) W.hd) _))) _)

theorem batch [Finite G] : Nat.card (z.N.A.batch B) ≤ 2^volumeLog W.s t := by
  rw [volumeLog,pow_add]
  exact (z.N.A.batch_width B _ z.widths.order).trans
    (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (z.row_width B hb))
      (letter_scan W.s (count z B hb)))

theorem tests : charge B.card t ≤ test W.s := by
  have h := z.row_threshold B hb
  rw [Nat.card_eq_fintype_card,Fintype.card_coe] at h
  exact vector_price W.s.r_pos ((Nat.le_add_right _ _).trans
    (Nat.le_pow_clog (by decide) (W.s.d+2))) h W.scale

theorem branching : Presentation.children B.card t ≤ z.perEntry :=
  (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (tests z B hb))).trans
    (z.row_calls B hb)

omit hb in
theorem cut : 48^B.card ≤ 2^(6*W.D) :=
  (Nat.pow_le_pow_left (by decide : 48 ≤ 2^6) B.card).trans
    ((pow_mul 2 6 B.card).ge.trans (Nat.pow_le_pow_right (by decide)
      (Nat.mul_le_mul_left 6 ((Finset.card_le_univ B).trans z.size))))

theorem entry [Finite G] [DecidableEq G] [Fintype P] [DecidableEq P] :
    48^B.card * (2^charge B.card t + (z.N.R.elements B).length *
      (2^BudgetTest.rowLog B.card t + 1)) ≤ 2^rowLog W.D W.s t := by
  have h := tests z B hb
  have hp : BudgetTest.rowLog B.card t ≤ test W.s := by unfold charge at h; omega
  have hi := (z.N.R.elements_order B).trans (batch z B hb)
  have hu := (up _).trans (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.succ_le_succ hp))
  have hv := Nat.mul_le_mul hi hu
  rw [← pow_add] at hv
  have hw := Nat.pow_le_pow_right (by decide : 0 < 2)
    (h.trans (show test W.s ≤ volumeLog W.s t + (test W.s + 1) by omega))
  refine (Nat.mul_le_mul (cut z B) (Nat.add_le_add hw hv)).trans ?_
  rw [← Nat.mul_two,← pow_succ,← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by unfold rowLog Selection.rowLog volumeLog; omega)

end Vector.Enumeration
end GI.Position.Batches.Mixed
