module

public import GIReduce.LogSquared.Positions.SpanBatch

@[expose] public section

/-!
# A single pointwise heavy subgroup for every scalar batch
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Service GI.Position GI.Position.Batches GI.Position.WreathAction

open GI.LogSquared.Coordinates GI.Vector.Coordinates GI.FiniteAlgebra Module
open GI.Position.Batches.Mixed
variable {G X ι : Type} [Group G] [Fintype X] [DecidableEq ι]
    {A : Layout G X ι} {w : ι → ℕ} {u p : ℕ} (D : Atlas A w u p)

namespace Chart
variable [DecidableEq X] {S : Type} [Group S] (η : S →* D.lifted.ambient)

variable (fixedNames : ∀ g, ∀ x : Heavy A w u, (η g).val.outer x.val = x.val)


attribute [local instance] Atlas.rightModule Atlas.rightTower ambientEq
attribute [local instance] pointType
open GI.FiniteAlgebra.Transport
variable [Fintype ι] [DecidableEq G] {r : ℕ} (h : LinearLayout A w u r p)
    (s : List A.ambient) (B : Short A w u r)

def heavyCore : Subgroup D.lifted.ambient :=
  Main D ⊓ ⨅ i : Light A w u, idle D.lifted.action i.val

omit [Fintype ι] [DecidableEq G] in
theorem core_le : heavyCore D ≤ batch D B.val := by
  intro g hg
  refine ⟨(within_iff _ _ _).mpr ?_,hg.1⟩
  intro i hi
  have hl : w (A.color i) < Nat.clog 2 (u+2) := by
    by_contra he
    exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun h => False.elim (he h)⟩)
  exact (idle_iff _).mp (Subgroup.mem_iInf.mp
    (show g ∈ ⨅ j : Light A w u, idle D.lifted.action j.val from hg.2) ⟨i,hl⟩)

omit [DecidableEq G] in
theorem core_test (g : batch D B.val) :
    idleLight D (batch D B.val).subtype g = true ↔
      g ∈ (heavyCore D).comap (batch D B.val).subtype := by
  rw [idleLight,decide_eq_true_eq,Subgroup.mem_comap,heavyCore,Subgroup.mem_inf,
    and_iff_right (show (batch D B.val).subtype g ∈ Main D from g.property.2),Subgroup.mem_iInf]
  exact forall_congr' fun _ => (idle_iff D.lifted.action).symm

omit [DecidableEq G] in
include h in
theorem core_index :
    ((heavyCore D).comap (batch D B.val).subtype).index ≤ 2^(extra*(r^2+(u+2))) := by
  have he : (heavyCore D).comap (batch D B.val).subtype =
      (light D (batch D B.val).subtype).ker :=
    Subgroup.ext fun g => (core_test D B g).symm.trans (idleLight_iff D _ g)
  rw [he,Subgroup.index_ker]
  exact (light_bound D (batch D B.val).subtype B.val (fun g => g.property) h.slots).trans
    (Nat.pow_le_pow_right (by decide) ((Nat.mul_le_mul_right _ B.property).trans (rounded r u)))

end Chart

end Mixed
end GI.LogSquared.Positions
end

