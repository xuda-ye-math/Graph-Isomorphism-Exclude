module

public import GIReduce.LogSquared.Coordinates.RowBranch
public import GIReduce.LogSquared.Coordinates.RowDimension

@[expose] public section

/-!
# The large-slot subgroup, number of letters and total alternating weight
-/

namespace GI.LogSquared.Coordinates
open GI.FiniteAlgebra GI.Vector.Coordinates Module Submodule
open GI.LogSquared.Classical GI.LogSquared.Classical.Natural GI.LogSquared.Classical.Twist.Data

variable {E V : Type} [Field E] [AddCommGroup V] [Module E V]

noncomputable section
open GI.Vector.Affine GI.LogSquared.Models

namespace Native

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d} {C : N.Chief}

open Equiv GI.Vector.Source
variable [Nontrivial N.V] [DecidableEq P]

namespace Row
variable (R : Row C)


theorem price : R.branch.index ≤ N.action.weight^200 := by
  apply (Atoms.branch_index R.labels R.J R.split.f (R.split.p R.labels R.J R.q)).trans
  apply Cutoff.fee R.big_count R.big_sum
  have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => R.large_test i)
  rwa [Finset.sum_const,Finset.card_univ,smul_eq_mul,Finset.sum_add_distrib,
    Finset.sum_const,Finset.card_univ,smul_eq_mul,mul_comm _ 2] at h

abbrev Points := Σ i : R.Big, Atoms.RetainedLetters (R.labels i)

theorem points : 2 ^ Fintype.card R.Points ≤ N.action.weight ^ 128 :=
  Atoms.total_retained R.labels (R.retained R.bigIn R.compressed) (dimensions R.bigIn)

def mass := Fintype.card R.Points + ∑ j, R.lightWidth j

theorem mass_bound : 2 ^ R.mass ≤ N.action.weight^258 := by
  rw [mass,pow_add,show 258 = 128+130 by rfl,pow_add N.action.weight]
  exact Nat.mul_le_mul R.points R.light_fee

theorem branch_bound : R.branch.index * 2 ^ R.mass ≤ N.action.weight^458 := by
  rw [show 458 = 200+258 by rfl,pow_add]
  exact Nat.mul_le_mul R.price R.mass_bound

set_option maxHeartbeats 750000 in
theorem branch_kernel :
    (N.action.left.comp R.group.subtype).ker ≤ R.branch := by
  intro g hg
  have hin : g.val ∈ N.action.left.ker := hg
  have hf : g ∈ R.split.f.ker := by
    apply (R.split.ker_iff g).mpr
    exact fun j => DFunLike.congr_fun (MonoidHom.mem_ker.mp (C.invisible_perm hin)) j.val
  let t : R.split.f.ker := ⟨g,hf⟩
  refine ⟨t,(Atoms.mem_restrict R.labels R.J (R.split.p R.labels R.J R.q) t).mpr ?_,rfl⟩
  intro j
  have he : R.q j (R.split.atFix j t) = 1 := by
    apply Subtype.ext
    exact (letterPerm_eq_one C _ _ _).mpr (C.movingAut_invisible _ _ hin)
  rw [SlotSplit.p_apply,he,map_one]
  exact Subgroup.one_mem _
end Row

end Native
end

end GI.LogSquared.Coordinates

