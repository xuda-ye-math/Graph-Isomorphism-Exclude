module

public import Isomorphism.First.Alternative.Candidate.Source.Dialogue
public import Isomorphism.First.Alternative.Candidate.Expansion

@[expose] public section

/-!
# A synchronous source algorithm supplies the large expansion

All control and suspension code is generated. The sole source operand
is a finite RAM block whose synchronous calls are proposed children.
The price of the entry and resume adapters increases the polynomial
exponent by at most one.
-/

noncomputable section

namespace GI.Graph.FirstPlans.Alternative.Candidate.Source

open GI.RAM GI.RAM.Driver

structure Algorithm (k : ℕ) (M : Strategy) where
  code : Block
  A : ℕ
  b : ℕ
  run : ∀ d (hd : 5 ≤ d) (x : Faithful.Input d) (hs : 1 < x.degree)
      (hp : (Scales.mk d).P < x.degree + 2) (g : Replies M.params x),
    (∀ y : Proposal M.params x, y.val.Good (g y)) →
    let q := (M.services d hd).passes.stage.expand x hs hp
    ∃ n, Eval (channel k x g) code (live x.degree x.payload.encode)
      (live x.degree (x.encodeReply (q.run g))) (q.requests g) n ∧
      n ≤ A * (x.degree + 2 + d + q.localCost g)^b

theorem price {N i n c A b : ℕ} (f : ℕ) (hi : i+2 ≤ N)
    (hc : c ≤ n) (hn : n ≤ A*N^b) :
    f*n + (17*i+20)*(c+1) ≤ (f*A + 20*(A+1))*N^(b+1) := by
  have hp : 0 < N := by omega
  rw [Nat.add_mul (f*A)]
  refine Nat.add_le_add ?_ ?_
  · rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (hn.trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp (by omega))))
  · rw [Nat.pow_succ',Nat.mul_mul_mul_comm]
    apply Nat.mul_le_mul (by omega)
    rw [Nat.add_mul,Nat.one_mul]
    exact Nat.add_le_add (hc.trans hn) (Nat.one_le_pow _ _ hp)

namespace Algorithm

variable {k : ℕ} {M : Strategy} (S : Algorithm k M)

def expansion : Expansion k M where
  body := lower k S.code
  A := factor S.code * S.A + 20*(S.A+1)
  b := S.b+1
  intervals := by
    intro d hd x hs hp g hg
    let q := (M.services d hd).passes.stage.expand x hs hp
    let B := compile (buffer k).saved (buffer k).temp S.code
    obtain ⟨n,he,hn⟩ := S.run d hd x hs hp g hg
    obtain ⟨m,run,bound⟩ := dialogue (g := g) q (start B x) he.path
    exact ⟨m,run,bound.trans (price _ (by omega) he.length_le hn)⟩

theorem compiled :
    S.expansion.body = lower k S.code ∧
      S.expansion.A = factor S.code * S.A + 20*(S.A+1) ∧ S.expansion.b = S.b+1 :=
  ⟨rfl,rfl,rfl⟩

end Algorithm

end GI.Graph.FirstPlans.Alternative.Candidate.Source
