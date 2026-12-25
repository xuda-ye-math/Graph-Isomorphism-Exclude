module

public import Isomorphism.First.Alternative.Candidate.Compile
public import Isomorphism.First.Alternative.Direct.Local

@[expose] public section

/-!
# One local structural expansion suffices

The structural code sees only a bare candidate dialogue. Its time
bound excludes the cost of testing and solving proposed children.
The generated program resolves the proposals and packs the saved
word into the recursive stack, with explicit uniform exponents.
-/

noncomputable section

namespace GI.Graph.FirstPlans.Alternative.Candidate

open GI.RAM GI.RAM.Driver GI.Graph.FirstPlans.Alternative.Direct

structure Expansion (k : ℕ) (M : Strategy) where
  body : Code
  A : ℕ
  b : ℕ
  intervals : ∀ d (hd : 5 ≤ d) (x : Faithful.Input d)
      (hs : 1 < x.degree) (hp : (Scales.mk d).P < x.degree + 2) (g : Replies M.params x),
    (∀ y : Proposal M.params x, y.val.Good (g y)) →
    let q := (M.services d hd).passes.stage.expand x hs hp
    ∃ n, Dialogue k body x g q (.start x.payload.encode) n ∧
      n ≤ A * (x.degree + 2 + d + q.localCost g)^b

def coefficient (k A : ℕ) := 5 + (244 + RAM.Window.directFactor (5+k))*A

theorem raw_price {n m N A b : ℕ} (k : ℕ) (hN : 0 < N)
    (hm : m ≤ 5 + fee k N * n) (hn : n ≤ A * N^b) :
    m ≤ coefficient k A * N^(120+b) := by
  rw [coefficient, Nat.add_mul]
  apply hm.trans
  refine Nat.add_le_add (Nat.le_mul_of_pos_right _ (Nat.pow_pos hN)) ?_
  rw [Nat.pow_add, Nat.mul_mul_mul_comm]
  exact Nat.mul_le_mul_left _ hn

theorem packed_price {m N A b : ℕ} (hN : 0 < N) (hm : m ≤ A * N^b) :
    (33*m+20)*m ≤ (33*A+20)*A*N^(b+b) := by
  have hb : 33*m + 20 ≤ (33*A+20)*N^b := by
    rw [Nat.add_mul, Nat.mul_assoc]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ hm) (Nat.le_mul_of_pos_right _ (Nat.pow_pos hN))
  rw [Nat.pow_add, Nat.mul_mul_mul_comm]
  exact Nat.mul_le_mul hb hm

namespace Expansion

variable {k : ℕ} {M : Strategy} (E : Expansion k M) (e : ℕ)

def raw := resolved k E.body

def large : Large k (drivers M e) where
  body := (buffer k).compile E.raw
  A := (33*coefficient k E.A + 20)*coefficient k E.A
  b := (120+E.b) + (120+E.b)
  intervals := by
    intro d hd x hs hp f hf
    let q := (M.services d hd).passes.stage.expand x hs hp
    let g : Replies M.params x := Query.induced (handle e x) f
    let N := x.degree + 2 + d + (q.substitute (handle e x)).localCost f
    have hN : 0 < N := by unfold N; omega
    have hx : x.degree+1 ≤ N := by unfold N; omega
    have hq : (q.substitute (handle e x)).localCost f ≤ N := Nat.le_add_left _ _
    have hc : q.localCost g ≤ (q.substitute (handle e x)).localCost f := by
      rw [Query.localCost_substitute]
      exact Nat.le_add_right _ _
    obtain ⟨n, localRun, hn⟩ := E.intervals d hd x hs hp g (induced_good e x f hf)
    have hn' : n ≤ E.A * N^E.b := hn.trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_left hc _) _))
    obtain ⟨m, run, hm⟩ := localRun.compile e f hs hp hx hq (Prefix.start _ _ _ _)
    have hm' := raw_price k hN hm hn'
    obtain ⟨l, packed, price⟩ := run.compiled (fun s h => clean s h) m
      (fun _ _ _ => by simp [Entry.bytes])
    rw [expansion e x M hd hs hp]
    exact ⟨l, packed, price.trans (packed_price hN hm')⟩

end Expansion

end GI.Graph.FirstPlans.Alternative.Candidate
