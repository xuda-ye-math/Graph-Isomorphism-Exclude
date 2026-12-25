module

public import GIMachine.Graph.Controller.Compare
public import GIReduce.Graph.Controller.Leaders

@[expose] public section

/-!
# Comparing the candidate anchor with a vertex

Two unary field lookups bring the peaks into registers 10 and 2.
On a tie the comparison uses the actual one-based labels in 9 and 3.
-/

namespace GI.RAM.GraphControl

open Gate GI.Graph.Search

variable {n src : ℕ} {s : State} {r : Rows n}

def rankGate : Gate :=
  both (leq 10 2) (either (negate (leq 2 10)) (leq 9 3))

def rankFee (n : ℕ) := leqFee (limit n) + (leqFee (limit n) + leqFee n)

def before (src : ℕ) : Gate := withField src 9 10 (withField src 3 2 rankGate)

def beforeFee (n : ℕ) :=
  vectorAccessFee n (limit n) + (vectorAccessFee n (limit n) + rankFee n)

theorem rankGate_spec (hc : Scratch s) (a b : Fin n) (ha : s.reg 9 = ones (a.val+1))
    (hb : s.reg 3 = ones (b.val+1)) (hx : s.reg 10 = ones (score r a))
    (hy : s.reg 2 = ones (score r b)) :
    Holds rankGate s (noLater r a b) (rankFee n) := by
  have xy := leq_spec hc (by unfold external; decide) (by unfold external; decide)
    hx hy (score_bound r a) (score_bound r b)
  have yx := leq_spec hc (by unfold external; decide) (by unfold external; decide)
    hy hx (score_bound r b) (score_bound r a)
  have ab := leq_spec hc (by unfold external; decide) (by unfold external; decide)
    ha hb a.isLt b.isLt
  rw [show decide (a.val+1 ≤ b.val+1) = decide (a.val ≤ b.val) by simp] at ab
  exact xy.both (yx.negate.either ab)

theorem before_spec (hc : Scratch s) (hs : 24 ≤ src)
    (v : s.reg src = (Codec.nat.vector n).put (score r))
    (h₁₀ : s.reg 10 = []) (h₂ : s.reg 2 = [])
    (a b : Fin n) (ha : s.reg 9 = ones (a.val+1)) (hb : s.reg 3 = ones (b.val+1)) :
    Holds (before src) s (noLater r a b) (beforeFee n) := by
  apply withVector hc (table := src) (key := 9) (dst := 10)
    (by unfold external; omega) (by unfold external; decide) (by unfold external; decide)
    (by omega) (by decide) h₁₀ _ (score_bound r) a v ha
  have next := hc.set (i := 10) (by unfold external; decide) (ones (score r a))
  apply withVector next (table := src) (key := 3) (dst := 2)
    (by unfold external; omega) (by unfold external; decide) (by unfold external; decide)
    (by omega) (by decide) (by simp [h₂]) _ (score_bound r) b
    (by simp [show src ≠ 10 by omega,v]) (by simp [hb])
  have h := next.set (i := 2) (by unfold external; decide) (ones (score r b))
  exact rankGate_spec h a b (by simp [ha]) (by simp [hb]) (by simp) rfl

def admissible (src : ℕ) : Gate := either (negate (marked 17 3)) (before src)

def admissibleFee (n : ℕ) := 32*n+16 + beforeFee n

theorem admissible_spec (hc : Scratch s) (hs : 24 ≤ src)
    (v : s.reg src = (Codec.nat.vector n).put (score r))
    (h₁₀ : s.reg 10 = []) (h₂ : s.reg 2 = [])
    (a b : Fin n) (ha : s.reg 9 = ones (a.val+1)) (hb : s.reg 3 = ones (b.val+1))
    (hm : s.reg 17 = List.ofFn (marks r a n)) :
    Holds (admissible src) s (decide (acceptable r a b)) (admissibleFee n) := by
  have check := before_spec hc hs v h₁₀ h₂ a b ha hb
  have mark := marked_spec hc (by unfold external; decide) (by unfold external; decide)
    b (marks r a n) hm hb
  rw [show decide (acceptable r a b) = (!marks r a n b || noLater r a b) by simp [acceptable]]
  exact mark.negate.either check

end GI.RAM.GraphControl
