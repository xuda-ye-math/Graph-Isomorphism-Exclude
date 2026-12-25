module

public import GIReduce.Bound.LogSquared.TerminalEntry.Marker

@[expose] public section

/-!
# Checking the full fibers of the displacement table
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

variable (D : Descent.Denominator N μ) (i : Subframe N μ M)
    (Z : GI.LogSquared.Affine.Rows seed m) (Y : Fin m → Fin m → M.Raw)
    (fix : M.action.left.ker ≤ Z.action.toPerm.ker)

include fix in
theorem cell_kernel (h : Accurate Z Y) (a b : Fin m) (z : GeneratorCoset M.G)
    (hz : matrix Z (Relative.presentation M) Y a b = some z) :
    (μ.comp i.into).ker ≤ listGroup z.generators := by
  have he := congrFun (congrFun (matrix_eq Z (Relative.presentation M) Y) a) b
  rw [aligned_exact,h,entries,hz] at he
  change RightSet (listGroup z.generators) z.rep = _ at he
  have hit := mem_rightSet_self (listGroup z.generators) z.rep
  rw [he] at hit
  intro g hg
  rw [← mul_mem_rightSet g z.rep,he]
  have hf := (Z.action.ker_iff_fixed g).mp (fix (i.fixed hg)) a
  have hm := (M.action.left_eq_one g).mp (i.fixed hg) (Z.source a)
  change M.action.act (g*z.rep) (Z.source a) = Z.target b ∧ Z.action.act a (g*z.rep) = b
  rw [M.action.act_mul,hm,Z.action.act_mul,hf]
  exact hit

def validateRows :=
  accepted Z (Relative.presentation M) Y &&
    (pairs m).all fun ab => Principal.inspect D i (matrix Z (Relative.presentation M) Y ab.1 ab.2)

include fix in
theorem valid_rows (h : Accurate Z Y) : validateRows D i Z Y = true := by
  rw [validateRows,Bool.and_eq_true,List.all_eq_true]
  exact ⟨accepts Z _ Y h,fun ⟨a,b⟩ _ => (Principal.inspect_iff D i _).mpr
    (cell_kernel i Z Y fix h a b)⟩

def checkedRows (ok : validateRows D i Z Y = true) :=
  table Z (Relative.presentation M) Y (Bool.and_eq_true_iff.mp ok).1

include fix in
theorem visible_rows (ok : validateRows D i Z Y = true) :
    Visible (μ.comp i.into) (checkedRows D i Z Y ok) := by
  refine ⟨i.fixed.trans fix,?_⟩
  intro a b
  have h := List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2
  exact (Principal.inspect_iff D i _).mp (h (a,b)
    (List.mem_product.mpr ⟨List.mem_finRange a,List.mem_finRange b⟩))

end GI.LogSquared.Wide.TerminalEntry
end
