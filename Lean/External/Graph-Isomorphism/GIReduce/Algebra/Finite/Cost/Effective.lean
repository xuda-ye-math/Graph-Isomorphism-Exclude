module

public import GIReduce.Algebra.Finite.Cost.Subspace
public import GIReduce.Algebra.Finite.Subspace.Effective

@[expose] public section

/-!
# Visit, depth and selector costs for the computed transporter

These reports read the actual decisions and returned cosets. Each main
selector run is charged its own number of stages. A commuting inspection
costs one stage. Width tests and dimension checks are visits but require
no selector stages. Evaluating the report separately may replay calls.
The bounds concern the solver's call tree, not time spent profiling it.
-/

namespace GI.FiniteAlgebra

open Module Dispatch

universe u v w

namespace Dispatch.Cost

variable {p : ℕ} [Fact p.Prime] {P : Type w} [Fintype P] [DecidableEq P]

def stageRate (P : Type w) [Fintype P] := (Fintype.card P ^ 2 + 1)^2

def stages (p : ℕ) [Fact p.Prime] (P : Type w) [Fintype P] [DecidableEq P] :
    Tariff.{u,v} p P (stageRate P) where
  search N hn := ⟨(N.search hn).visits,N.search_visits hn⟩
  simple _ _ _ := ⟨1,Nat.one_le_pow _ _ (Nat.succ_pos _)⟩
  narrow _ _ _ := free _
  zero _ _ := free _

def height (n : ℕ) := 4*n+(4*n^2+2)+2

def leaves (n : ℕ) := (n+1)^30 * ((n^2+1)^30+1)

variable {N : Frame.{u,v} p P}

def affineProfile (x : Affine N) :
    Report (stageRate P) (x.solve (effective p P)).work (4*N.dimension+2) :=
  affine (stages p P) (effective p P) x

theorem affine_counts (x : Affine N) :
    let r := affineProfile x
    let n := N.dimension
    r.depth ≤ 4*n+2 ∧ r.visits ≤ (n+1)^30 * (4*n+2) ∧
      r.charge ≤ (n+1)^30 * (4*n+2) * stageRate P := by
  have hv := (affineProfile x).visits_bound.trans
    (Nat.mul_le_mul_right _ (x.solve_work (effective p P)))
  exact ⟨(affineProfile x).shallow,hv,
    (affineProfile x).charge_le.trans (Nat.mul_le_mul_right _ hv)⟩

end Dispatch.Cost

namespace Transport.LinearQuestion

universe f
variable {F : Type f} {H : Type u} {V : Type v} {P : Type w}
  [Field F] [Finite F] [Group H] [AddCommGroup V] [Module F V] [Fintype P]
  [DecidableEq H] [DecidableEq P] (q : LinearQuestion F H V P)
  {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) F] (d : Coordinates (ZMod p) F)

def profile :
    Cost.Report (Cost.stageRate P) (q.leaves d)
      (Cost.height (finrank (ZMod p) F * q.dimension)) := by
  rw [← q.frame_dimension d (Coordinates.readBasis q.basis)]
  exact Cost.rows (Cost.stages p P) (Dispatch.effective p P)
    (q.task d (Coordinates.readBasis q.basis))

theorem profile_counts :
    let r := q.profile d
    let n := finrank (ZMod p) F * q.dimension
    r.depth ≤ Cost.height n ∧
    r.visits ≤ Cost.leaves n * Cost.height n ∧
    r.charge ≤ Cost.leaves n * Cost.height n * Cost.stageRate P := by
  have hv := (q.profile d).visits_bound.trans (Nat.mul_le_mul_right _ (q.leaves_bound d))
  exact ⟨(q.profile d).shallow,hv,(q.profile d).charge_le.trans (Nat.mul_le_mul_right _ hv)⟩

theorem profile_basis {e : ℕ} (b : Basis (Fin e) (ZMod p) F) :
    let r := q.profile (Coordinates.readBasis b)
    let n := e * q.dimension
    r.depth ≤ Cost.height n ∧
    r.visits ≤ Cost.leaves n * Cost.height n ∧
    r.charge ≤ Cost.leaves n * Cost.height n * Cost.stageRate P := by
  have h := q.profile_counts (Coordinates.readBasis b)
  have he : finrank (ZMod p) F = e := by rw [finrank_eq_card_basis b,Fintype.card_fin]
  exact he ▸ h

end Transport.LinearQuestion
end GI.FiniteAlgebra
