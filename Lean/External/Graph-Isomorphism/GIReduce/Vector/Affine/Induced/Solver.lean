module

public import GIReduce.Vector.Affine.Induced.Price

@[expose] public section

/-!
# The principal affine leaf

This procedure needs only the dichotomy for automorphism groups of
nonabelian simple sections and the short-domain engine. It returns the
complete vector transporter on the original permutation cover. Counts
are structural requests, with local permutation and matrix work separate.
-/

noncomputable section

namespace GI.Vector.Affine

open GI.Tables.Fixed.Recognition

variable {p d a k s W : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]

namespace Frame

def buildCost (d m n : ℕ) :=
  let scans := m * m^2
  let rounds := scans * n^2
  scans + rounds + rounds*(n^2+1) + scans*listingBound d n

def totalCost (d a k R m n W : ℕ) :=
  buildCost d m n + (positionCost d a k R m + W + scalarCost d m n W)

variable (N : Frame.{0,0} p P d) (E : Short.Engine) (H : Simple.ExceptionalAut.{0} d a)
    (R : ℕ) (hs : N.action.Simple) (hn : 0 < N.dimension) (v w : N.V)

def linear : LinearAnswer N v w :=
  let t := N.chain H R hs hn
  let z := t.result.finish v w E hs
  ⟨z.answer,z.exact,t.scans+t.rounds+t.steps+t.listed + z.charge⟩

theorem linear_bound (hR : 1 < R) (hm : N.dimension ≤ R^k)
    (hw : Short.Rate E (domainCost d a N.dimension) W) :
    (N.linear E H R hs hn v w).charge ≤ totalCost d a k R N.dimension (Fintype.card P) W := by
  let t := N.chain H R hs hn
  have hr := t.length.trans (Nat.mul_le_mul_right _ t.bound)
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add t.bound hr)
    (t.work.trans (Nat.mul_le_mul_right _ hr))) (t.limit.trans (Nat.mul_le_mul_right _ t.bound)))
    (t.result.finish_bound v w E hs hR hm hw)

end Frame

def principal (E : Short.Engine) (H : Simple.ExceptionalAut.{0} d a) (k : ℕ) :
    LinearSolver d k where
  run := by
    intro _ t _ _ _ _ N _ hn hs v w
    exact N.linear E H (d+2+Nat.clog 2 t) hs hn v w

end GI.Vector.Affine
