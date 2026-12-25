module

public import GIReduce.Bound.Ordinary.TopPrincipal.Stabilize.Affine

@[expose] public section

/-!
# Exact coordinate transport from a projective answer

Solve the scalar equation over the original label stabilizer. If the
source reading is zero the line condition is already exact. The work
limit also covers absence of a projective solution.
-/

noncomputable section

namespace GI.Vector.Affine.Frame.Coordinate.Chart.Action

open GI.FiniteAlgebra GI.FiniteAlgebra.Transport Module

variable {p d k n b : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {N : Frame.{0,0} p P d} {C : Chart N} {i : Fin C.count}
    {F V : Type} [Field F] [DecidableEq F] [Finite F] [Algebra (ZMod p) F]
    [AddCommGroup V] [Module F V] (A : C.Action i F V)
    (e : Basis (Fin n) F V) (B : Basis (Fin k) (ZMod p) F) (x : N.VectorPair)

def exactHit (z : A.Hit (A.π x.source) (A.π x.target)) :
    Dispatch.Result (C.fixed x i) 0 ((k+1)^30) := by
  let t := (z.equation e B).solve (Dispatch.effective p P)
  refine ⟨Dispatch.Result.shift z.S.subtype z.coset.rep t.answer,?_,t.work,?_⟩
  · erw [Dispatch.Result.shift_exact,t.correct]
    have he : (z.equation e B).solutions =
        {g : z.S | g.val*z.coset.rep ∈ C.fixed x i} := by
      ext g
      erw [z.equation_iff e B g]
      exact (A.fixed_iff _ _).symm
    erw [he,Dispatch.Result.shifted_hits]
    exact Set.inter_eq_self_of_subset_left ((A.fixed_subset x).trans z.exact.ge)
  exact t.bound.trans (Nat.mul_le_mul_right _
    (Nat.pow_le_pow_left (Nat.add_le_add_right (z.dimension e B).le 1) 30))

omit [DecidableEq P] [DecidableEq F] [Finite F] [Algebra (ZMod p) F] in
theorem zero_source (hv : A.π x.source = 0) :
    A.lines (A.π x.source) (A.π x.target) = C.fixed x i := by
  apply Set.Subset.antisymm _ (A.fixed_subset x)
  rintro g ⟨c,hc⟩
  apply (A.fixed_iff x g).mpr
  rw [hv,map_zero,smul_zero] at hc
  rw [hv,map_zero,hc]

def restore (a : Tables.Answer (C.labels.stabilizer i))
    (h : answers a = A.lines (A.π x.source) (A.π x.target)) :
    Dispatch.Result (C.fixed x i) 0 ((k+1)^30) :=
  match a with
  | none => ⟨none,Set.Subset.antisymm (Set.empty_subset _) ((A.fixed_subset x).trans h.ge),
      0,Nat.zero_le _⟩
  | some z =>
    if hv : pivot e (A.π x.source) = none then
      ⟨some z,h.trans (A.zero_source x ((pivot_none _ _).mp hv)),0,Nat.zero_le _⟩
    else A.exactHit e B x ⟨z,h,fun he => hv ((pivot_none _ _).mpr he)⟩

def recover (r : Dispatch.Result (A.lines (A.π x.source) (A.π x.target)) 0 b) :
    Dispatch.Result (C.fixed x i) 0 (b + n + (k+1)^30) :=
  let z := A.restore e B x r.answer r.correct
  ⟨z.answer,z.correct,r.work + n + z.work,by
    have h₁ := r.bound
    have h₂ := z.bound
    simp only [add_zero,zero_add,mul_one] at h₁ h₂ ⊢
    exact Nat.add_le_add (Nat.add_le_add_right h₁ n) h₂⟩

def entry (hg : GammaHat d N.G)
    (r : Dispatch.Result (A.lines (A.π x.source) (A.π x.target)) 0 b) :
    C.Local x i (b + n + (k+1)^30) :=
  C.fromDispatch x i hg (A.recover e B x r)

end GI.Vector.Affine.Frame.Coordinate.Chart.Action
