module

public import Isomorphism.First.Alternative.Promotion.Word
public import Isomorphism.First.Alternative.Promoted.Services
public import Isomorphism.First.Alternative.Candidate.Source.Expansion

@[expose] public section

/-!
# Promotion at the live call boundary

The remaining partition routine writes only a block key and kernel
generators next to the original payload. Register preparation, both
compressions, the promoted payload and the full lift vector are
produced here with no calls.
-/

noncomputable section
namespace GI.Graph.FirstPlans.Alternative.Promoted

open GI.RAM GI.Faithful Candidate.Source

variable {k d : ℕ}

theorem live_write (a : Context k d) (n : ℕ) (w : Bits) :
    (live n [] a).set 0 w = live n w a := by
  change (((a.base.set 0 []).set 28 a.tail).set (parent k) (ones n)).set 0 w =
    ((a.base.set 0 w).set 28 a.tail).set (parent k) (ones n)
  rw [State.swap_set _ (show parent k ≠ 0 by unfold parent; omega),
    State.swap_set _ (show 28 ≠ 0 by decide),State.set_set]

theorem live_ports (a : Context k d) (n : ℕ) :
    FrameTable.Promotion.Ports (6+k) (live n [] a) := by
  constructor
  · intro i hi
    change (((a.base.set 0 []).set 28 a.tail).set (parent k) (ones n)).reg i = []
    rw [State.set_other _ (show i ≠ parent k by unfold parent; omega),
      State.set_other _ (show i ≠ 28 by omega)]
    by_cases h : i = 0
    · rw [h,State.set_here]
    rw [State.set_other _ h]
    exact a.ready.1.2 i (.inl ⟨by omega,by omega⟩)
  · intro i hi
    rw [live,State.set_other _ (show i ≠ parent k by unfold parent; omega)]
    exact plain_free a [] i (by omega)

theorem promote {x : Faithful.Input d} {p : Bound.Monomial} (t : Terminal x p) (k : ℕ) :
    Batch (FrameTable.Promotion.word (6+k))
      (live (k := k) (d := d) x.degree (FrameTable.Promotion.input t))
      (live x.degree (FrameTable.Promotion.output t))
      ((FrameTable.Promotion.factor (6+k)+180)*(x.degree+2)^FrameTable.Promotion.exponent) := by
  intro a
  have h := FrameTable.Promotion.word_run t (6+k) _ (live_ports a x.degree)
  rw [live_write,live_write] at h
  exact h

theorem sum_bound {A B a b i j n m N : ℕ} (pos : 0 < N) (hi : i ≤ N) (hj : j ≤ N)
    (hn : n ≤ A*i^a) (hm : m ≤ B*j^b) :
    1+n+m ≤ (1+A+B)*N^(max a b) := by
  rw [Nat.add_mul,Nat.add_mul,Nat.one_mul]
  exact Nat.add_le_add (Nat.add_le_add (Nat.one_le_pow _ _ pos)
    (hn.trans (Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left hi _).trans
      (Nat.pow_le_pow_right pos (le_max_left a b))))))
    (hm.trans (Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left hj _).trans
      (Nat.pow_le_pow_right pos (le_max_right a b)))))

structure Partitioner (k : ℕ) (pick : TerminalSelector := initialSelector) where
  code : Program
  A : ℕ
  b : ℕ
  run : ∀ d (hd : 5 ≤ d) (x : Faithful.Input d) (hs : 1 < x.degree),
    (Scales.mk d).P < x.degree+2 →
    Batch code (live (k := k) (d := d) x.degree x.payload.encode)
      (live x.degree (FrameTable.Promotion.input (pick.choose hd x hs)))
      (A*(x.degree+2+d)^b)

namespace Partitioner

variable {pick : TerminalSelector} (C : Partitioner k pick)

def entry := Program.seq C.code (FrameTable.Promotion.word (6+k))

def coefficient := 1 + C.A + (FrameTable.Promotion.factor (6+k)+180)

def power := max C.b FrameTable.Promotion.exponent

theorem enter (x : Faithful.Input d) (hd : 5 ≤ d) (hs : 1 < x.degree)
    (hp : (Scales.mk d).P < x.degree+2) :
    Batch C.entry (live (k := k) (d := d) x.degree x.payload.encode)
      (live x.degree (FrameTable.Promotion.output (pick.choose hd x hs)))
      (C.coefficient*(x.degree+2+d)^C.power) :=
  ((C.run d hd x hs hp).seq (promote (pick.choose hd x hs) k)).mono
    (sum_bound (by omega) le_rfl (by omega) le_rfl le_rfl)

end Partitioner

end GI.Graph.FirstPlans.Alternative.Promoted
