module

public import GIReduce.Vector.Homogeneous.Quartic.Terminal.Descent.Follow
public import GIReduce.Vector.Homogeneous.Quartic.Terminal.Descent.Price

@[expose] public section

/-!
# The affine recursion on a fixed root cover

A call of dimension m uses at most 2m - 1 nodes and m simple
procedures. Passing to the stabilizer on the lower child does not
change the dimension or the faithful permutation domain.
-/

noncomputable section

namespace GI.Vector.Homogeneous.Terminal.Descent

open GI.Faithful GI.Tables GI.Bound GI.Quartic

variable {p d n : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N M : Affine.Frame.{0,0} p P d} {L : Type} [Group L] {μ : N.G →* L}
    {r : Rates} {w c : Monomial}

structure Denominator (N : Affine.Frame.{0,0} p P d) (μ : N.G →* L) where
  gens : List N.G
  generated : listGroup gens = μ.ker
  short : gens.length ≤ Fintype.card P ^ 2

theorem node_sum (C : M.Cut) :
    1 + (nodes C.upper.dimension + nodes C.lower.dimension) = nodes M.dimension := by
  have := C.upper_pos
  have := C.lower_pos
  have := C.sum_eq
  unfold nodes
  omega

variable [DecidableEq P] (hd : 5 ≤ d) (l : Denominator N μ)

theorem Denominator.checked (i : Subframe N μ M) (s : List M.G)
    (hs : s.length ≤ Nat.card P * Nat.card P) :
    GI.FiniteAlgebra.PermutationProgram.Computes N.domain.ρ
      (program i l.gens s) (i.permits l.gens s) (checks (Fintype.card P)) :=
  program_spec i l.gens s l.short hs

def leaf (i : Subframe N μ M) (x : Affine.Job M) (h : M.Bounds n) (hn : 0 < M.dimension)
    (hs : M.action.Simple) (hx : i.Silent x) (A : Simple N μ n r w c) :
    Run N μ n r w c x := by
  let y := A i x h hn hs hx
  refine ((y.map (result := x.Exact) M.clip x.clip_good).charge (node M n)).widen ?_ ?_
  · have hm : 0 < nodes M.dimension := by unfold nodes; omega
    exact (node_bound hd h w).trans (Nat.le_mul_of_pos_left _ hm)
  exact Nat.le_mul_of_pos_left _ hn

def join (i : Subframe N μ M) (x : Affine.Job M) (C : M.Cut) (h : M.Bounds n)
    (hx : i.Silent x) (a : Run N μ n r w c (x.quotient C)) (b : Next i x C n r w c) :
    Run N μ n r w c x := by
  let y := a.bind (result := x.Exact) (follow i x C hx l.gens l.generated b)
  refine (y.charge (node M n)).widen ?_ ?_
  · rw [← node_sum C, Nat.add_mul 1,one_mul,Nat.add_mul]
    exact Nat.add_le_add_right ((Nat.le_add_right _ _).trans (node_bound hd h w)) _
  rw [← Nat.add_mul, Nat.add_comm C.upper.dimension, C.sum_eq]

def build (A : Simple N μ n r w c) {M : Affine.Frame.{0,0} p P d}
    (i : Subframe N μ M) (x : Affine.Job M) (h : M.Bounds n)
    (hn : 0 < M.dimension) (hx : i.Silent x) : Run N μ n r w c x := by
  match M.select hn with
  | .inr hs => exact leaf hd i x h hn hs.down hx A
  | .inl C =>
    exact join hd l i x C h hx
      (build A (i.upper C) (x.quotient C) (h.upper C) C.upper_pos (i.upper_silent x hx C))
      fun b hb ht hv =>
        build A (i.lower C b.generators ht) (x.checkedResidual C b hv)
          (h.lower C b.generators hb) C.lower_pos (i.lower_silent x hx C b ht hv)
termination_by M.dimension
decreasing_by
  · exact C.upper_lt
  · exact C.lower_lt

end GI.Vector.Homogeneous.Terminal.Descent
