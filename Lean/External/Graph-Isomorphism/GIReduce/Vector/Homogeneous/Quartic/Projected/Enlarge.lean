module

public import GIReduce.Vector.Homogeneous.Quartic.Projected.Kernel

@[expose] public section

/-!
# Completing one cell along the old top kernel

Adjoin only the old kernel elements that fix the source label. The
result retains the movement constraint and the old top image exactly.
The stabilizer need not be normal in the covering group.
-/

noncomputable section

namespace GI.Vector.Homogeneous.Relative

open GI.FiniteAlgebra.Transport GI.Vector.Homogeneous.Split

private theorem enlarge_iff {G H : Type} [Group G] [Group H] (f : G →* H)
    {B D : Subgroup G} (h : B ≤ D) (x : G) :
    x ∈ B ⊔ (f.ker ⊓ D) ↔ x ∈ D ∧ f x ∈ B.map f := by
  constructor
  · intro hx
    have hi : B ≤ (B.map f).comap f := fun g hg => ⟨g,hg,rfl⟩
    have hk : f.ker ⊓ D ≤ (B.map f).comap f := inf_le_left.trans (f.ker_le_comap _)
    exact ⟨sup_le h inf_le_right hx,sup_le hi hk hx⟩
  rintro ⟨hx,y,hy,he⟩
  have hz : x*y⁻¹ ∈ f.ker ⊓ D :=
    ⟨MonoidHom.mem_ker.mpr (by rw [map_mul,map_inv,he,mul_inv_cancel]),
      D.mul_mem hx (D.inv_mem (h hy))⟩
  have hr : x*y⁻¹*y ∈ B ⊔ (f.ker ⊓ D) :=
    Subgroup.mul_mem _ ((show f.ker ⊓ D ≤ B ⊔ (f.ker ⊓ D) from le_sup_right) hz)
      ((show B ≤ B ⊔ (f.ker ⊓ D) from le_sup_left) hy)
  rwa [inv_mul_cancel_right] at hr

variable {p d u w t : ℕ} [Fact p.Prime] {P I : Type} [Fintype P] [Fintype I]
    [DecidableEq P] [DecidableEq I] {N : GI.Vector.Affine.Frame.{0,0} p P d}
    (A : Relative N u w t) (S : System A.linear A.top.ker I)

def projectEnlarge (i : I) (b : N.Clipped) : N.Raw :=
  b.data.map fun c => ⟨c.generators ++ A.blockRows S i A.roots,c.rep⟩

theorem projectEnlarge_iff (i j : I) (b : N.Clipped)
    (move : ∀ g ∈ answers b.data, (A.onBlocks S).act i g = j) (x : N.G) :
    x ∈ answers (A.projectEnlarge S i b) ↔
      (A.onBlocks S).act i x = j ∧ A.output x ∈ A.output '' answers b.data := by
  unfold projectEnlarge
  cases hb : b.data with
  | none =>
    change False ↔ _ ∧ A.output x ∈ A.output '' (∅ : Set N.G)
    simp
  | some c =>
    rw [hb] at move
    change ∀ g ∈ RightSet (listGroup c.generators) c.rep, _ at move
    have hr := move c.rep (mem_rightSet_self _ _)
    have hf : listGroup c.generators ≤ A.fix S i := by
      intro g hg
      have he := move (g*c.rep) ((mul_mem_rightSet _ _ _).mpr hg)
      rw [RightAction.act_mul] at he
      change (A.onBlocks S).act i g = i
      simpa only [RightAction.act_inv] using
        congrArg (fun k => (A.onBlocks S).act k c.rep⁻¹) (he.trans hr.symm)
    change x ∈ RightSet (listGroup (c.generators ++ A.blockRows S i A.roots)) c.rep ↔
      _ ∧ A.output x ∈ A.output '' RightSet (listGroup c.generators) c.rep
    rw [mem_rightSet,listGroup_append,A.blockRows_roots,enlarge_iff _ hf,
      project_coset,mem_rightSet,map_mul,map_inv,fix,RightAction.mem_stabilizer,
      RightAction.act_mul,RightAction.act_eq_iff,inv_inv,hr,eq_comm]

end GI.Vector.Homogeneous.Relative
