module

public import GIReduce.Vector.Homogeneous.Quartic.Terminal.Descent.Interface

@[expose] public section

/-!
# Checking the upper coset before the residual call

With an incorrect answer the dialogue can stop early. If it continues,
the upper generators pass the row checks and their image contains the
full invisible subgroup. At a correct answer both tests necessarily pass.
-/

namespace GI.Vector.Homogeneous.Terminal.Descent

open GI.Faithful GI.Tables GI.Bound GI.Quartic GI.FiniteAlgebra.Transport

variable {p d n : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {N M : Affine.Frame.{0,0} p P d} {L : Type} [Group L] {μ : N.G →* L}
    {r : Rates} {w c : Monomial}

def nodes (m : ℕ) := 2*m - 1

abbrev Run (N : Affine.Frame.{0,0} p P d) (μ : N.G →* L) (n : ℕ) (r : Rates)
    (w c : Monomial) (x : Affine.Job M) :=
  Stage d n r (Relative.presentation N) μ x.Exact
    (nodes M.dimension * (rate w).eval (workScale d) n)
    (M.dimension * c.eval (Scales.mk d).P n)

variable (i : Subframe N μ M) (x : Affine.Job M) (C : M.Cut)

abbrev Next (n : ℕ) (r : Rates) (w c : Monomial) :=
  ∀ (b : GeneratorCoset M.G), b.generators.length ≤ Nat.card P * Nat.card P →
    μ.ker ≤ (listGroup b.generators).map i.into →
    ∀ h : (x.quotient C).Valid b, Run N μ n r w c (x.checkedResidual C b h)

def follow (hx : i.Silent x) (l : List N.G) (hl : listGroup l = μ.ker)
    (next : Next i x C n r w c) (a : C.upper.Clipped) :
    Stage d n r (Relative.presentation N) μ (fun b => (x.quotient C).Exact a → x.Exact b)
      (nodes C.lower.dimension * (rate w).eval (workScale d) n)
      (C.lower.dimension * c.eval (Scales.mk d).P n) := by
  match he : a.data with
  | none =>
    refine (Stage.done M.reject ?_).widen (Nat.zero_le _) (Nat.zero_le _)
    intro ha
    rw [Affine.Job.Exact,he] at ha
    exact (x.noQuotient C ha.symm).correct
  | some b =>
    have exact_of (ha : (x.quotient C).Exact a) : b.solutions = (x.quotient C).solutions := by
      rw [Affine.Job.Exact,he] at ha
      exact ha
    if h : (x.quotient C).Valid b then
      if h' : i.permits l b.generators then
        let ht := (i.permits_iff l hl _).mp h'
        refine (next b (a.short b he) ht h).map (Affine.Job.liftClipped C b) ?_
        intro z hz ha
        exact x.restored_exact C b h (exact_of ha) z hz
      else
        refine (Stage.done M.reject ?_).widen (Nat.zero_le _) (Nat.zero_le _)
        intro ha
        exact False.elim (h' ((i.permits_iff l hl _).mpr
          ((i.upper C).contains _ (i.upper_silent x hx C) b (exact_of ha))))
    else
      refine (Stage.done M.reject ?_).widen (Nat.zero_le _) (Nat.zero_le _)
      intro ha
      exact False.elim (h (((x.quotient C).valid_iff _).mpr (exact_of ha).le))

end GI.Vector.Homogeneous.Terminal.Descent
