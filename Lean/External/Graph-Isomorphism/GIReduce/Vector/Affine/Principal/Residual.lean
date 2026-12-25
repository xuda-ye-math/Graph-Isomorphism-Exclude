module

public import GIReduce.Vector.Affine.Principal.Rows
public import GIReduce.Algebra.Finite.Selection.Run
public import GIReduce.Algebra.Finite.Affine.Transport

@[expose] public section

/-!
# Restoring an exact vector from its annihilator

After one annihilator transporter, move the target back. The
source-line stabilizer has a commuting image on the line. Its exact
vector condition is a principal affine equation in that image.
-/

noncomputable section

namespace GI.Vector.Affine.Frame

open GI.FiniteAlgebra Module

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    (N : Frame.{0,0} p P d)

open Transport

def projectiveSet (v u : N.V) :=
  {g : N.G | N.action.adjoint.subspaces.act (N.action.annihilator v) g =
    N.action.annihilator u}

theorem projective_mem (v u : N.V) (g : N.G) :
    g ∈ N.projectiveSet v u ↔ N.action.annihilator (N.action.act g v) =
      N.action.annihilator u := by
  rw [projectiveSet,Set.mem_ofPred_eq,N.action.move_annihilator]

theorem vector_subset (v u : N.V) :
    {g | N.action.act g v = u} ⊆ N.projectiveSet v u :=
  fun g hg => (N.projective_mem v u g).mpr (congrArg _ hg)

structure Match (v u : N.V) where
  coset : GeneratorCoset N.G
  exact : coset.solutions = N.projectiveSet v u

namespace Match

variable {N} {v u : N.V} (M : N.Match v u)

abbrev S := listGroup M.coset.generators

def target := N.action.act M.coset.rep⁻¹ u

theorem rep_mem : M.coset.rep ∈ N.projectiveSet v u := M.exact ▸ mem_rightSet_self _ _

theorem residual_mem :
    N.action.annihilator M.target = N.action.annihilator v := by
  rw [target,← N.action.move_annihilator]
  exact (N.action.adjoint.subspaces.act_eq_iff _ _ _).mp M.rep_mem

theorem stabilizes (g : N.G) (hg : g ∈ M.S) :
    N.action.annihilator (N.action.act g v) = N.action.annihilator v := by
  have he : g*M.coset.rep ∈ N.projectiveSet v u := by
    rw [← M.exact]
    exact mem_rightSet.mpr (by rwa [mul_inv_cancel_right])
  rw [← N.action.move_annihilator]
  have hh : N.action.adjoint.subspaces.act (N.action.annihilator v) g =
      N.action.adjoint.subspaces.act (N.action.annihilator u) M.coset.rep⁻¹ := by
    symm
    apply (N.action.adjoint.subspaces.act_eq_iff _ _ _).mp
    rw [← RightAction.act_mul]
    exact he
  exact hh.trans ((N.action.adjoint.subspaces.act_eq_iff _ _ _).mp M.rep_mem)

variable (hs : N.action.Simple) (hv : v ≠ 0)

include hs hv in
theorem on_line (g : N.G) (hg : g ∈ M.S) : N.action.act g v ∈ N.action.line N.opBasis v :=
  N.action.ann_le_line N.opBasis hs hv (M.stabilizes g hg).ge

def residual : Dispatch.Frame p P where
  G := M.S
  V := N.action.line N.opBasis v
  π := N.π.comap M.S.subtype
  faithful := fun _ _ h => Subtype.ext (N.faithful h)
  points := N.points
  full := N.full
  gens := asMembers M.S M.coset.generators rfl
  generated := asMembers_generated _ _ _
  action := N.action.onLine N.opBasis v M.S (M.on_line hs hv)
  coords := N.lineData v
  solvable := N.action.onLine_solvable N.opBasis v M.S (M.on_line hs hv)
    (N.endomorphism_field hs (nontrivial_of_ne v 0 hv))

def source : (M.residual hs hv).V := (⟨v,N.action.mem_line N.opBasis v⟩ : N.action.line N.opBasis v)

def goal : (M.residual hs hv).V :=
  (⟨M.target,N.action.ann_le_line N.opBasis hs hv M.residual_mem.ge⟩ : N.action.line N.opBasis v)

def equation : Dispatch.Affine (M.residual hs hv) where
  f g := (M.residual hs hv).action.act g (M.source hs hv) - M.source hs hv
  cocycle g k := by
    dsimp only
    rw [(M.residual hs hv).action.act_mul,map_sub,sub_add_sub_cancel]
  target := M.goal hs hv - M.source hs hv

theorem equation_iff (g : M.S) :
    g ∈ (M.equation hs hv).solutions ↔ N.action.act g.val v = M.target := by
  change (M.residual hs hv).action.act g (M.source hs hv) - M.source hs hv =
    M.goal hs hv - M.source hs hv ↔ _
  rw [sub_left_inj]
  exact Subtype.ext_iff

end Match
end GI.Vector.Affine.Frame
