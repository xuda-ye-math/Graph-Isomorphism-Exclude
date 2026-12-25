module

public import GIReduce.Algebra.Finite.Cost.Selector.Field

@[expose] public section

/-!
# Right transversals at the actual branching nodes

The parameter m in a block decision is bounded by the number of
labels and hence by the square of the coordinate reserve. The kernel
list may be longer than the original generator list by one block
growth allowance. Before the first stage compute the final
derived list of the current permutation cover once.
-/

namespace GI.FiniteAlgebra.Dispatch.Cost.Selector

open PermutationProgram Position.Batches

universe u v w
variable {p : ℕ} [Fact p.Prime] {P : Type w} [Fintype P] [DecidableEq P]
    {N : Frame.{u,v} p P} {c : Capacity P} {h : ℕ} (e : Fits c N h)

def cap (b : ℕ) := b^29 + (b^2)^14

def branchLimit (d b g : ℕ) :=
  transversalUnits g (cap b) (memberUnits d b (g+growth b))

include e in
theorem branch_spec (s : List N.G) (hs : s.length ≤ c.g + growth c.b)
    (k : ℕ) (hk : k ≤ cap c.b) :
    Computes N.π (transversal (member N.points s) N.gens k)
      (transversals N.gens k N.π N.points N.faithful N.full s)
      (branchLimit (Fintype.card P) c.b c.g) :=
  transversal_spec _ N.π _ _ (Sift.fastMember_correct N.π N.faithful N.points N.full s)
    (member_spec N.π N.points e.points s hs) N.gens e.count k hk

def branch (d : N.Decision) (hd : Frame.Decision.fits N d) :
    Fee (branchLimit (Fintype.card P) c.b c.g) := by
  cases d with
  | cut _ => exact free _
  | commuting s _ _ =>
    have ht := (Nat.pow_le_pow_left (N.dimension_width.trans e.width) 29).trans
      (Nat.le_add_right _ ((c.b^2)^14))
    exact ⟨_,(branch_spec e s ((show s.length ≤ _ from hd).trans
      (e.degree.trans (Nat.le_add_right _ _))) _ ht).bound⟩
  | blocks s m _ _ B =>
    have hb := hd.1.trans (hd.2.1.trans e.pairCount)
    have ht := (Nat.pow_le_pow_left hb 14).trans (Nat.le_add_left _ (c.b^29))
    exact ⟨_,(branch_spec e s (hd.2.2.2.trans (Nat.add_le_add e.count e.added)) _ ht).bound⟩

def phase (d b g z : ℕ) := derivedUnits d b g (d*d) + (z * fieldUnits d b g + branchLimit d b g)

def main (hn : 0 < N.dimension) : Fee (phase (Fintype.card P) c.b c.g (stageRate P)) :=
  plus ⟨_,(derived_spec N.π N.faithful N.points N.full e.points N.gens e.count
    (Fintype.card P * Fintype.card P)).bound⟩
    (plus (stagesFee hn (stage e hn)) (branch e _ (Frame.search_fits hn)))

def rates (p : ℕ) [Fact p.Prime] (c : Capacity P) : Rates.{u,v} p c where
  phase := phase (Fintype.card P) c.b c.g (stageRate P)
  body := 0
  start _ := free _
  main e hn := main e hn
  simple _ _ := free _
  narrow _ _ _ := free _
  affine _ _ _ := free _
  subspace _ _ _ _ := free _
  cut _ _ _ _ _ _ := free _
  gather _ _ _ _ _ _ := free _

end GI.FiniteAlgebra.Dispatch.Cost.Selector
