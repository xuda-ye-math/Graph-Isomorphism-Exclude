module

public import GIReduce.Vector.Affine.Principal.Residual
public import GIReduce.Vector.Affine.Cuts.Charge

@[expose] public section

/-!
# Complete vector transport from one projective transporter

The residual affine invocation is computed by the verified solvable
image procedure. Its scalar length and number of terminal calls are
bounded independently of the order of the original group.
-/

noncomputable section

namespace GI.Vector.Affine.Frame

open GI.FiniteAlgebra Module

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    (N : Frame.{0,0} p P d)

open Transport

variable [DecidableEq P]

namespace Match

variable {N} {v u : N.V} (M : N.Match v u) (hs : N.action.Simple) (hv : v ≠ 0)

omit [DecidableEq P] in
theorem dimension_le : (M.residual hs hv).dimension ≤ N.dimension := by
  rw [Dispatch.Frame.dimension_eq,N.dimension_eq]
  exact Submodule.finrank_le (N.action.line N.opBasis v)

omit [DecidableEq P] in
theorem rows_le : (M.residual hs hv).coords.gens.length ≤ N.width ^ 2 ∧
    (M.residual hs hv).coords.tests.length ≤ N.width := by
  change (N.lineData v).gens.length ≤ _ ∧ (N.lineData v).tests.length ≤ _
  simp only [lineData,Coordinates.innerRows,List.length_map,List.length_attach]
  exact ⟨N.lineRows_length v,le_max_right _ _⟩

def run := (M.equation hs hv).solve (Dispatch.effective p P)

theorem run_le : (M.run hs hv).work ≤ (N.dimension+1)^30 :=
  ((M.equation hs hv).solve_work _).trans (Nat.pow_le_pow_left
    (Nat.add_le_add_right (M.dimension_le hs hv) 1) 30)

def answer := Dispatch.Result.shift M.S.subtype M.coset.rep (M.run hs hv).answer

theorem exact_answer : answers (M.answer hs hv) = {g | N.action.act g v = u} := by
  erw [answer,Dispatch.Result.shift_exact,(M.run hs hv).correct]
  let U : Set N.G := {g | N.action.act g v = u}
  have he : (M.equation hs hv).solutions = {g : M.S | g.val * M.coset.rep ∈ U} := by
    ext g
    erw [M.equation_iff]
    change N.action.vectors.act v g.val = N.action.vectors.act u M.coset.rep⁻¹ ↔
      N.action.vectors.act v (g.val * M.coset.rep) = u
    rw [N.action.vectors.act_mul,N.action.vectors.act_eq_iff _ u,eq_comm]
  change (fun g : M.S => M.S.subtype g * M.coset.rep) '' (M.equation hs hv).solutions = U
  erw [he,Dispatch.Result.shifted_hits]
  exact Set.inter_eq_self_of_subset_left ((N.vector_subset v u).trans M.exact.ge)

def finish : LinearAnswer N v u := ⟨M.answer hs hv,M.exact_answer hs hv,(M.run hs hv).work⟩

end Match

def restoreLine {v u : N.V} (hs : N.action.Simple) (hv : v ≠ 0)
    (z : Option (GeneratorCoset N.G)) (hz : answers z = N.projectiveSet v u) :
    LinearAnswer N v u :=
  match z with
  | none => ⟨none,Set.Subset.antisymm (Set.empty_subset _) ((N.vector_subset v u).trans hz.ge),0⟩
  | some b => ((⟨b,hz⟩ : N.Match v u)).finish hs hv

theorem restoreLine_le {v u : N.V} (hs : N.action.Simple) (hv : v ≠ 0)
    (z : Option (GeneratorCoset N.G)) (hz : answers z = N.projectiveSet v u) :
    (N.restoreLine hs hv z hz).charge ≤ (N.dimension+1)^30 := by
  cases z with
  | none => exact Nat.zero_le _
  | some b => exact ((⟨b,hz⟩ : N.Match v u)).run_le hs hv

end GI.Vector.Affine.Frame
