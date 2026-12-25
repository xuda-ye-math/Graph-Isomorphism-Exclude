module

public import GIMachine.Graph.Controller.Anchors
public import GIReduce.Graph.Controller.Eligibility

@[expose] public section

/-!
# Gates for the greedy traversal

The candidate registers 9 and 3 use one-based labels. Register 30
contains a vector with zero for an unassigned source and otherwise
the one-based label of its image. Testing target availability scans
this entire vector without changing it.
-/

namespace GI.RAM.GraphControl

open Gate GI.Graph.Search GI.Graph.Greedy

variable {n cap i j key : ℕ} {s : State} {r t : Rows n}

def sameField (i j : ℕ) : Gate := withField i 9 10 (withField j 3 11 (equal 10 11))

def sameFee (n cap : ℕ) := vectorAccessFee n cap + (vectorAccessFee n cap + (32*cap+18))

theorem sameField_spec (hc : Scratch s) (hi : 24 ≤ i) (hj : 24 ≤ j)
    (f g : Fin n → ℕ) (hf : ∀ x, f x ≤ cap) (hg : ∀ x, g x ≤ cap)
    (li : s.reg i = (Codec.nat.vector n).put f) (lj : s.reg j = (Codec.nat.vector n).put g)
    (h₁₀ : s.reg 10 = []) (h₁₁ : s.reg 11 = []) (a b : Fin n)
    (ha : s.reg 9 = ones (a.val+1)) (hb : s.reg 3 = ones (b.val+1)) :
    Holds (sameField i j) s (decide (f a = g b)) (sameFee n cap) := by
  apply withVector hc (table := i) (key := 9) (dst := 10)
    (by unfold external; omega) (by unfold external; decide) (by unfold external; decide)
    (by omega) (by decide) h₁₀ f hf a li ha
  have h := hc.set (i := 10) (by unfold external; decide) (ones (f a))
  apply withVector h (table := j) (key := 3) (dst := 11)
    (by unfold external; omega) (by unfold external; decide) (by unfold external; decide)
    (by omega) (by decide) (by simp [h₁₁]) g hg b
    (by simp [show j ≠ 10 by omega,lj]) (by simp [hb])
  exact (holds_equal (h.set (i := 11) (by unfold external; decide) (ones (g b)))
    (i := 10) (j := 11) (x := f a) (y := g b)
    (by unfold external; decide) (by unfold external; decide) (by simp) rfl).mono
    (by have := hf a; have := hg b; omega)

def unassigned (key : ℕ) : Gate := withField 30 key 10 (.branch (.empty 10))
def unassignedFee (n : ℕ) := vectorAccessFee n n + 1

theorem unassigned_spec (hc : Scratch s) (hk : key < 4 ∨ key = 9)
    (v : Fin n → ℕ) (hv : ∀ x, v x ≤ n) (reg : s.reg 30 = (Codec.nat.vector n).put v)
    (h₁₀ : s.reg 10 = []) (x : Fin n) (hx : s.reg key = ones (x.val+1)) :
    Holds (unassigned key) s (decide (v x = 0)) (unassignedFee n) := by
  apply withVector hc (table := 30) (key := key) (dst := 10)
    (by unfold external; decide) (by unfold external; omega) (by unfold external; decide)
    (by decide) (by omega) h₁₀ v hv x reg hx
  intro yes no t cost tail
  obtain ⟨_,e,h⟩ := tail
  have test : (Test.empty 10).eval (s.set 10 (ones (v x))) = decide (v x = 0) := by
    rw [Bool.eq_iff_iff]
    simp only [Test.eval,State.set_here,List.isEmpty_iff_length_eq_zero,ones_length,decide_eq_true_eq]
  exact ⟨_,.branch (by rw [test]; exact e),by omega⟩

def unusedTarget : Gate := all 7 2 6 (negate (withField 30 2 10 (equal 10 3)))
def unusedFee (n : ℕ) := allCost n (vectorAccessFee n n + (32*n+18))

theorem unusedTarget_spec (hc : Scratch s) (h₇ : s.reg 7 = ones n) (h₂ : s.reg 2 = [])
    (v : Fin n → ℕ) (hv : ∀ x, v x ≤ n) (reg : s.reg 30 = (Codec.nat.vector n).put v)
    (h₁₀ : s.reg 10 = []) (b : Fin n) (hb : s.reg 3 = ones (b.val+1)) :
    Holds unusedTarget s (decide (∀ x, v x ≠ b.val+1)) (unusedFee n) := by
  apply holds_all (fun x => v x ≠ b.val+1) h₇ h₂ hc.spare (by decide) (by decide) (by decide)
  intro x
  rw [show decide (v x ≠ b.val+1) = !decide (v x = b.val+1) by simp]
  apply Holds.negate
  have h := hc.set (i := 2) (by unfold external; decide) (ones (x.val+1))
  apply withVector h (table := 30) (key := 2) (dst := 10)
    (by unfold external; decide) (by unfold external; decide) (by unfold external; decide)
    (by decide) (by decide) (by simp [h₁₀]) v hv x (by simp [reg]) rfl
  exact (holds_equal (h.set (i := 10) (by unfold external; decide) (ones (v x)))
    (i := 10) (j := 3) (x := v x) (y := b.val+1)
    (by unfold external; decide) (by unfold external; decide) rfl (by simp [hb])).mono
    (by have := hv x; omega)

def mayCompare : Gate :=
  both (marked 28 9) (both (sameField 24 26) (both (sameField 25 27)
    (both (unassigned 9) unusedTarget)))

def checkFee (n : ℕ) :=
  32*n+16 + (sameFee n n + (sameFee n (limit n) + (unassignedFee n + unusedFee n)))

theorem mayCompare_spec (hc : Scratch s) (h₇ : s.reg 7 = ones n) (h₂ : s.reg 2 = [])
    (h₁₀ : s.reg 10 = []) (h₁₁ : s.reg 11 = [])
    (v : Fin n → ℕ) (hv : ∀ x, v x ≤ n) (reg : s.reg 30 = (Codec.nat.vector n).put v)
    (a b : Fin n) (ha : s.reg 9 = ones (a.val+1)) (hb : s.reg 3 = ones (b.val+1))
    (hm : s.reg 28 = List.ofFn (leader r))
    (li : s.reg 24 = (Codec.nat.vector n).put (componentSize r))
    (lj : s.reg 26 = (Codec.nat.vector n).put (componentSize t))
    (pi : s.reg 25 = (Codec.nat.vector n).put (score r))
    (pj : s.reg 27 = (Codec.nat.vector n).put (score t)) :
    Holds mayCompare s (eligible r t v a b) (checkFee n) := by
  have marked := marked_spec hc (by unfold external; decide) (by unfold external; decide)
    a (leader r) hm ha
  have size := sameField_spec hc (by decide) (by decide) _ _
    (componentSize_bound r) (componentSize_bound t) li lj h₁₀ h₁₁ a b ha hb
  have peak := sameField_spec hc (by decide) (by decide) _ _
    (score_bound r) (score_bound t) pi pj h₁₀ h₁₁ a b ha hb
  have free := unassigned_spec hc (by decide) v hv reg h₁₀ a ha
  have unused := unusedTarget_spec hc h₇ h₂ v hv reg h₁₀ b hb
  exact marked.both (size.both (peak.both (free.both unused)))

end GI.RAM.GraphControl
