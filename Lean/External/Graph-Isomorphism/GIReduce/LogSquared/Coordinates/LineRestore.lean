module

public import GIReduce.LogSquared.Coordinates.LineEquation
public import GIReduce.Bound.Ordinary.TopPrincipal.Stabilize.Recover

@[expose] public section

/-!
# Solving the remaining scalar and preserving both zero cases
-/

namespace GI.LogSquared.Coordinates


noncomputable section
namespace LineCorrection
open GI.FiniteAlgebra GI.FiniteAlgebra.Transport Module GI.Vector.Affine.Frame.Coordinate

variable {H F V : Type} [Group H] [Field F] [AddCommGroup V] [Module F V]

variable {p k n : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    [DecidableEq F] [Algebra (ZMod p) F]
    {b : ℕ} [DecidableEq P] [DecidableEq H] [Finite F]
    (ρ : LinearRight F H V) (e : Basis (Fin n) F V)
    (Y : GI.Service.Domain H P) (B : Basis (Fin k) (ZMod p) F) (v w : V)

def exactHit (z : Hit ρ v w) :
    Dispatch.Result (exactSet ρ v w) 0 ((k+1)^30) := by
  let t := (z.equation e Y B).solve (Dispatch.effective p P)
  refine ⟨Dispatch.Result.shift z.S.subtype z.coset.rep t.answer,?_,t.work,?_⟩
  · erw [Dispatch.Result.shift_exact,t.correct]
    have he : (z.equation e Y B).solutions =
        {g : z.S | g.val*z.coset.rep ∈ exactSet ρ v w} := by
      ext g
      erw [z.equation_iff e Y B g]
      rfl
    erw [he,Dispatch.Result.shifted_hits]
    exact Set.inter_eq_self_of_subset_left ((subset ρ v w).trans z.exact.ge)
  exact t.bound.trans (Nat.mul_le_mul_right _
    (Nat.pow_le_pow_left (Nat.add_le_add_right (z.dimension e Y B).le 1) 30))

omit [DecidableEq H] [DecidableEq P] [DecidableEq F] [Finite F] [Algebra (ZMod p) F] in
theorem zero_source (hv : v = 0) :
    lines ρ v w = exactSet ρ v w := by
  apply Set.Subset.antisymm _ (subset ρ v w)
  rintro g ⟨c,hc⟩
  change ρ.act g v = w
  rw [hv,map_zero,smul_zero] at hc
  rw [hv,map_zero,hc]

def restore (a : Tables.Answer H)
    (h : answers a = lines ρ v w) :
    Dispatch.Result (exactSet ρ v w) 0 ((k+1)^30) :=
  match a with
  | none => ⟨none,Set.Subset.antisymm (Set.empty_subset _) ((subset ρ v w).trans h.ge),
      0,Nat.zero_le _⟩
  | some z =>
    if hv : pivot e v = none then
      ⟨some z,h.trans (zero_source ρ v w ((pivot_none _ _).mp hv)),0,Nat.zero_le _⟩
    else exactHit ρ e Y B v w ⟨z,h,fun he => hv ((pivot_none _ _).mpr he)⟩

def recover (r : Dispatch.Result (lines ρ v w) 0 b) :
    Dispatch.Result (exactSet ρ v w) 0 (b + n + (k+1)^30) :=
  let z := restore ρ e Y B v w r.answer r.correct
  ⟨z.answer,z.correct,r.work + n + z.work,by
    have h₁ := r.bound
    have h₂ := z.bound
    simp only [add_zero,zero_add,mul_one] at h₁ h₂ ⊢
    exact Nat.add_le_add (Nat.add_le_add_right h₁ n) h₂⟩


end LineCorrection
end
end GI.LogSquared.Coordinates

