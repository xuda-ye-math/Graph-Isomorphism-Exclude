module

public import GIReduce.Bound.LogSquared.TerminalEntry.Solve
public import GIReduce.Bound.LogSquared.Equations.Projected
public import GIReduce.Vector.Homogeneous.Quartic.Terminal.Nonprincipal.Visible

@[expose] public section

/-!
# Invisible elements fix every row of the short displacement roster
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.TerminalEntry
open GI.Bound GI.Tasks GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.Vector.Homogeneous GI.FiniteAlgebra.Transport
open Track GI.Faithful.Ordinary.Frame.Mixed
open GI.Vector.Homogeneous.Relative GI.Faithful.Ordinary.Frame.Quartic.Threshold
variable {d e p u w v l t work calls : ℕ} {j : Internal d} {R : Frame j} {c : Rules}
    [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {N : GI.Vector.Affine.Frame.{0,0} p P d}
    {A : Relative N u w v} {C : Split.Cyclic A.top.ker d u} (S : A.LiftList C)
open Focused

open GI.Tables Terminal Equations GI.FiniteAlgebra
variable {L : Type} [Group L] {μ : N.G →* L} {M : GI.Vector.Affine.Frame.{0,0} p P d}
    {x : GI.Vector.Affine.Job M} {seed : x.Seed} {m : ℕ}

open GI.LogSquared.Affine

theorem fixed_marker {r : seed.Index} (z : Marker seed r) [DecidableEq (M.G ⧸ seed.B)] :
    M.action.left.ker ≤ z.rows.action.toPerm.ker := by
  intro g hg
  apply (z.roster.action.ker_iff_fixed g).mpr
  intro a
  apply z.roster.injective
  rw [z.roster.equivariant,← z.value]
  let b : seed.S := ⟨seed.q (z.tag a),Subgroup.mem_map_of_mem _ (z.rows.inside a)⟩
  have hx : (seed.shift g b).val = b.val := by rw [seed.shift_kernel hg]; rfl
  unfold GI.Vector.Affine.Job.Seed.shift at hx
  rw [MulAut.conjNormal_apply,inv_inv] at hx
  exact hx

theorem fixed_prepared (y : x.Seed) (hs : M.action.Simple)
    (h : ¬ GI.Vector.Affine.Principal M.action x.f) (main : GI.CFSG) :
    M.action.left.ker ≤ (prepare y hs h main).rows.action.toPerm.ker := by
  unfold GI.LogSquared.Affine.prepare
  let _ : DecidablePred (· ∈ y.B) := fun g =>
    decidable_of_iff (M.domain.member y.lower.gens g = true)
      ((M.domain.member_iff _ _).trans (by rw [y.lower.generated]))
  exact fixed_marker (GI.LogSquared.Affine.select y (y.label 1) main)

end GI.LogSquared.Wide.TerminalEntry
end
